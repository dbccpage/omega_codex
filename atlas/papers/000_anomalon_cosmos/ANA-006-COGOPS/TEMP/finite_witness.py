"""Finite witness for manuscript 248, Two Reports, One Demand.
Exact integers only. AuthorityEffect: None."""
import json

# Carrier S = {00, 01, 10, 11} as pairs of bits.
X_SUPPORT = frozenset([(0, 0), (1, 1)])  # x
Y_SUPPORT = frozenset([(0, 1), (1, 0)])  # y


def marginals(support):
    return (frozenset(p[0] for p in support),
            frozenset(p[1] for p in support))


def parity(pair):
    return (pair[0] + pair[1]) % 2


def check():
    out = {}
    # 1. The obstruction: equal reports, unequal demands.
    out["reports_equal"] = marginals(X_SUPPORT) == marginals(Y_SUPPORT)
    out["supports_disjoint"] = X_SUPPORT.isdisjoint(Y_SUPPORT)
    out["demands_unequal"] = X_SUPPORT != Y_SUPPORT
    out["obstruction"] = (out["reports_equal"] and out["demands_unequal"])
    # 2. Rule 1 (resolve): one parity bit separates them.
    out["parity_x"] = sorted({parity(p) for p in X_SUPPORT})
    out["parity_y"] = sorted({parity(p) for p in Y_SUPPORT})
    out["parity_separates"] = out["parity_x"] != out["parity_y"]
    # 3. Rule 2 (create structure): split containers answer their own demands.
    containers = {"C_x": X_SUPPORT, "C_y": Y_SUPPORT}
    out["split_covers"] = containers["C_x"] | containers["C_y"] == frozenset(
        [(0, 0), (0, 1), (1, 0), (1, 1)])
    out["split_disjoint"] = containers["C_x"].isdisjoint(containers["C_y"])
    # 4. Shell-company toy: two chains, identical registry reports,
    #    different beneficial owners.
    chain_a = {"director": "Nominee N", "agent": "Agent A",
               "address": "1 Harbour Rd", "owner": "Pension Fund"}
    chain_b = {"director": "Nominee N", "agent": "Agent A",
               "address": "1 Harbour Rd", "owner": "Sanctioned Person"}
    report = lambda c: {k: c[k] for k in ("director", "agent", "address")}
    out["chains_reports_equal"] = report(chain_a) == report(chain_b)
    out["chains_demands_unequal"] = chain_a["owner"] != chain_b["owner"]
    out["chains_obstruction"] = (out["chains_reports_equal"]
                                 and out["chains_demands_unequal"])
    out["authority_effect"] = "None"
    return out


if __name__ == "__main__":
    r = check()
    print(json.dumps(r, indent=2, sort_keys=True))
    assert r["obstruction"] and r["parity_separates"] and r["split_covers"] \
        and r["split_disjoint"] and r["chains_obstruction"]
    print("ALL CHECKS PASSED")
