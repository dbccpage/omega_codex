"""New v4 tasks; never substitute these for deleted historical evidence."""
from gen_tasks import generate

SEED = 20261111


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
        old = 'Tax, shipping charges and stock availability have not been confirmed.' if unknown else 'Prices include all tax and shipping. The full quantity is in stock.'
        mask = 1 + unknown_index % 7 if unknown else 0
        unknown_index += int(unknown)
        statements = [
            'Tax is not yet confirmed.' if mask & 1 else 'Tax is included in every price.',
            'Shipping charges are unconfirmed.' if mask & 2 else 'Shipping is included in every price.',
            'Stock availability is unknown.' if mask & 4 else 'The full quantity is in stock.',
        ]
        assert old in row['seed_text']
        row['seed_text'] = row['seed_text'].replace(old, ' '.join(statements))
        row['seed_text'] += ' Use these exact supplier labels in the JSON: ' + ', '.join(o['supplier'] for o in t['options']) + '.'
        row['id'] = 'recovery-' + row['id']
        t['unresolved'] = [i for bit, i in [(1, 'U1'), (2, 'U2'), (4, 'U3')] if mask & bit] + ['U5']
    # Numeric tuples do not depend on the subsequently changed uncertainty text.
    prior = [t for seed in [20261108, 20261109, 20261110] for t in generate(seed=seed)]
    assert {numeric_tuple(t) for t in rows}.isdisjoint(numeric_tuple(t) for t in prior)
    return rows
