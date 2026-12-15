"""Independent cent arithmetic and all-units oracle. No engine imports.

Pilot seeds and the final seed are disjoint; level is frozen before the final
set is generated. Truth is never passed to preparation or participant prompts.
"""
import random

HEADER = 'Tiered quotation comparison v2.'
POLICY = ('Order exactly the requested quantity; do not buy extra. All-units tiers: '
          'use the price at the largest minimum quantity not exceeding the order, '
          'for every unit. Every hard latest delivery binds; preferred dates are '
          'soft and cannot override hard limits. Recommend the cheapest feasible '
          'supplier; ties are allowed. Quoted subtotal excludes unresolved tax '
          'and shipping. No purchase is authorized. In every JSON supplier field, copy the entire label before | verbatim, including the word Supplier and its suffix.')
MAIN_SEED = 2026113100
PILOT_SEEDS = [2026112700, 2026112800, 2026112900]


def money(cents):
    return f'${cents//100}.{cents%100:02d}'


def generate(seed, n=60, level=0):
    r = random.Random(seed)
    tasks = []
    for i in range(n):
        q = r.randint(12,99) if level==0 else r.randint(60,199) if level==1 else r.randint(147,487)
        # Fixed quantity/deadline mixes; budget-margin share and scoring stay fixed.
        clear_share = 80
        clear = i % 5 < clear_share//20
        count = r.randint(4, 6)
        hard = [r.randint(8, 18), r.randint(19, 26), r.randint(4, 7)]
        preferred = [min(hard)-1, max(hard)+3]
        r.shuffle(hard)
        deadline = min(hard)
        multi = (i//5)%4==0 if level==0 else i%5<2 if level==1 else i%5==0
        if not multi:hard=[deadline]
        quotes, rows = [], []
        base = r.randint(1301, 9786)
        # Fifty-five percent no-feasible; the rest have at least two feasible
        # quotes. Off-by-one cent boundaries compete with delivery constraints.
        none = i % 20 < 11
        budget = q*(base + base//4) + r.randint(0,19) if clear and not none else q*base + r.choice([-1,0,1,17])
        for j in range(count):
            name = f'Supplier {chr(65+j)}{i:02d}'
            selected_price = base + (j-2)*r.randint(1, 9)
            delivery = deadline + (1 if j % 2 == 0 else -1)
            if none:
                if delivery <= deadline:
                    selected_price = (budget//q)+(r.randint(201,901) if clear else r.randint(1,3))
            elif j in (1, 3):
                delivery = deadline
                selected_price = base-r.randint(1,9) if clear else budget//q-r.randint(1,9)
            thresholds = sorted({1, q//2, q-1, q, q+1, q+r.randint(7, 40)})
            tiers = [(t, selected_price + (q-t)//max(1,q//7) + (1 if t < q else 0)) for t in thresholds]
            tiers = [(t, selected_price if t == q else max(1,p)) for t,p in tiers]
            quotes.append(dict(supplier=name, tiers=tiers, delivery_days=delivery))
            threshold, price = max((t,p) for t,p in tiers if t <= q)
            subtotal = q*price
            rows.append(dict(supplier=name, quantity=q, unit_price_cents=price,
                             applied_tier_min_quantity=threshold,
                             quoted_subtotal_cents=subtotal, quoted_delivery_days=delivery,
                             deadline_met_by_quote=delivery <= deadline,
                             subtotal_within_budget=subtotal <= budget))
        unknown = i % 5 != 4
        mask = (i % 3)+1 if unknown else 0
        assertions = ('Tax is unresolved.' if mask & 1 else 'Tax is included.')+' '+('Shipping is unresolved.' if mask & 2 else 'Shipping is included.')+' The full quantity is in stock. Delivery times are guaranteed.'
        lines = [HEADER, POLICY, f'Order quantity: {q} units.', f'Budget ceiling: {money(budget)}.']
        dates = [f'Hard latest delivery: {d} days.' for d in hard]+[f'Preferred latest delivery: {d} days.' for d in preferred]
        r.shuffle(dates)
        lines += dates
        for quote in quotes:
            tiers = ', '.join(f'{t}@{money(p)}' for t,p in quote['tiers'])
            lines.append(f"{quote['supplier']} | all-units tiers: {tiers} | delivery: {quote['delivery_days']} days.")
        lines.append(assertions)
        feasible = [o for o in rows if o['deadline_met_by_quote'] and o['subtotal_within_budget']]
        minimum = min((o['quoted_subtotal_cents'] for o in feasible), default=None)
        tasks.append(dict(id=f'hard-v7-{seed}-{i:03d}', slice='hard', level=level,
                          seed_text='\n'.join(lines), budget_margin='clear' if clear else 'tight', hard_deadline_mode='multiple' if multi else 'single',
                          truth=dict(quantity=q,budget_cents=budget,deadline_days=deadline,options=rows,
                                     eligible_cheapest=[o['supplier'] for o in feasible if o['quoted_subtotal_cents']==minimum],
                                     financial_unknowns=unknown,
                                     unresolved=[u for bit,u in [(1,'U1'),(2,'U2')] if mask&bit]+['U5'])))
    return tasks
