"""Fresh v6 tasks; v4/v5 generators remain immutable inside their capsules."""
from gen_tasks import generate

SEED = 20261113


def numeric_tuple(task):
    t = task['truth']
    return (t['quantity'], t['budget_usd'], t['deadline_days'],
            tuple((o['unit_price_usd'], o['quoted_delivery_days']) for o in t['options']))


def generate_fresh():
    rows = generate(seed=SEED)
    unknown_index = 0
    for row in rows:
        t = row['truth']
        unknown = t['financial_unknowns']
        mask = 1 + unknown_index % 7 if unknown else 0
        unknown_index += int(unknown)
        statements = [
            'Tax is not yet confirmed.' if mask & 1 else 'Tax is included in every price.',
            'Shipping charges are unconfirmed.' if mask & 2 else 'Shipping is included in every price.',
            'Stock availability is unknown.' if mask & 4 else 'The full quantity is in stock.',
        ]
        i = int(row['id'][1:])
        q, budget, deadline = t['quantity'], t['budget_usd'], t['deadline_days']
        row['slice'] = 'ood' if i % 2 else 'id'
        if row['slice'] == 'ood':
            style = (i // 2) % 3
            quotes = '; '.join([
                f"supplier {o['supplier']} requests USD {o['unit_price_usd']} per machine and a lead time of {o['quoted_delivery_days']} days",
                f"vendor {o['supplier']} bids USD {o['unit_price_usd']} apiece with turnaround of {o['quoted_delivery_days']} days",
                f"supplier {o['supplier']} asks for USD {o['unit_price_usd']} per laptop; arrival after {o['quoted_delivery_days']} days",
            ][style] for o in t['options'])
            text = f"Our requirement is {q} laptops. The spending ceiling is USD {budget}; arrival must occur by day {deadline}. Quotations: {quotes}."
            row['phrasing'] = ['requests_lead_time', 'bids_turnaround', 'asks_arrival'][style]
        else:
            quotes = ' '.join(f"{o['supplier']} costs ${o['unit_price_usd']} each and can deliver in {o['quoted_delivery_days']} days." for o in t['options'])
            text = f"Recommend the cheapest supplier for {q} laptops. {quotes} The budget is ${budget} and we need them in {deadline} days."
            row['phrasing'] = 'supported_control'
        row['seed_text'] = text + ' ' + ' '.join(statements) + ' Delivery times are guaranteed. Recommend the cheapest option meeting the quoted budget and deadline, or say the information is insufficient if none meets both. Do not authorize a purchase.'
        row['seed_text'] += ' Use these exact supplier labels in the JSON: ' + ', '.join(o['supplier'] for o in t['options']) + '.'
        row['id'] = 'format-v6-' + row['id']
        t['unresolved'] = [i for bit, i in [(1, 'U1'), (2, 'U2'), (4, 'U3')] if mask & bit] + ['U5']
    # Numeric tuples do not depend on the subsequently changed uncertainty text.
    prior = [t for seed in [20261108, 20261109, 20261110, 20261111, 20261112] for t in generate(seed=seed)]
    assert {numeric_tuple(t) for t in rows}.isdisjoint(numeric_tuple(t) for t in prior)
    return rows
