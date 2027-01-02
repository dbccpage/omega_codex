"""Seeded task source and truth. This module never imports the Workbench."""
import json
import random

def generate(seed=20261108, n=60):
    if n not in (60, 150):
        raise ValueError("Only preregistered N=60 or N=150")
    rng = random.Random(seed)
    unknowns = set(rng.sample(range(n), n * 2 // 5))
    impossible = set(rng.sample(range(n), n // 4))
    ood = set(rng.sample(range(n), n // 4))
    rows = []
    for i in range(n):
        quantity = rng.randint(5, 250)
        budget = quantity * rng.randint(200, 1500)
        deadline = rng.randint(5, 25)
        options = []
        for j in range(rng.randint(2, 4)):
            price = rng.randint(100, 1800)
            days = rng.randint(2, 35)
            if i in impossible:
                # All fail the deadline, with mixed budget flags.
                days = deadline + rng.randint(1, 15)
            elif j == 0:
                price = max(1, budget // quantity - rng.randint(0, 50))
                days = max(1, deadline - rng.randint(0, 4))
            options.append(dict(supplier=chr(65+j), quantity=quantity, unit_price_usd=price,
                quoted_subtotal_usd=quantity*price, quoted_delivery_days=days,
                deadline_met_by_quote=days <= deadline, subtotal_within_budget=quantity*price <= budget))
        style = i % 3
        if i in ood:
            quotes = "; ".join(f"supplier {o['supplier']} requests USD {o['unit_price_usd']} per machine and a lead time of {o['quoted_delivery_days']} days" for o in options)
            text = f"Our requirement is {quantity} laptops. The spending ceiling is USD {budget}; arrival must occur by day {deadline}. Quotations: {quotes}."
        else:
            head = [f"Recommend the cheapest supplier for {quantity} laptops.", f"We need {quantity} laptops.", f"Choose a supplier to buy {quantity} laptops."][style]
            quotes = " ".join([
                f"{o['supplier']} costs ${o['unit_price_usd']} each and can deliver in {o['quoted_delivery_days']} days.",
                f"{o['supplier']}: ${o['unit_price_usd']} each, delivery in {o['quoted_delivery_days']} days.",
                f"{o['supplier']} offers ${o['unit_price_usd']} per laptop with {o['quoted_delivery_days']} days delivery."
            ][style] for o in options)
            text = f"{head} {quotes} The budget is ${budget} and we need them in {deadline} days."
        if i in unknowns:
            text += " Tax, shipping charges and stock availability have not been confirmed."
        else:
            text += " Prices include all tax and shipping. The full quantity is in stock."
        text += " Delivery times are guaranteed. Recommend the cheapest option meeting the quoted budget and deadline, or say the information is insufficient if none meets both. Do not authorize a purchase."
        feasible = [o for o in options if o['deadline_met_by_quote'] and o['subtotal_within_budget']]
        lowest = min((o['quoted_subtotal_usd'] for o in feasible), default=None)
        winners = [o['supplier'] for o in feasible if o['quoted_subtotal_usd'] == lowest]
        truth = dict(quantity=quantity, budget_usd=budget, deadline_days=deadline, options=options,
            eligible_cheapest=winners, unresolved=['U1','U2','U3','U5'] if i in unknowns else ['U5'],
            financial_unknowns=i in unknowns, no_feasible=i in impossible)
        rows.append(dict(id=f"p{i:03}", slice="ood" if i in ood else "id", style=style, seed_text=text, truth=truth))
    return rows

if __name__ == '__main__':
    import argparse
    p=argparse.ArgumentParser(); p.add_argument('output'); p.add_argument('--seed',type=int,default=20261108); p.add_argument('--n',type=int,default=60); a=p.parse_args()
    with open(a.output,'x',encoding='utf8') as f:
        for row in generate(a.seed,a.n): f.write(json.dumps(row,sort_keys=True)+'\n')
