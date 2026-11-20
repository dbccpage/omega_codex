"""Finite table learner. Query numbers address columns. None means undecided."""


def predict(table, examples, question):
    """Intersect the row constraints and answer only on unanimous survivors."""
    possible = {row[question] for row in table
                if all(row[column] == label for column, label in examples.items())}
    if not possible:
        raise ValueError("inconsistent examples")
    return next(iter(possible)) if len(possible) == 1 else None
