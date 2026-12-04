"""Independent rational bounds for the published relative Gershgorin margins."""
import math
from fractions import Fraction
from interval_ldlt import field_numerators


def check_ratios(den, s, radical_bits=128, comparison_bits=64):
    unit, grid = 1 << radical_bits, 1 << comparison_bits
    roots = [math.isqrt(d << (2 * radical_bits)) for d in (2,3,6)]
    n = len(s)
    diag = [field_numerators(s[i][i],roots,unit) for i in range(n)]
    by_row_lo, by_row_hi = [0]*n, [0]*n
    row_squares, support = [0]*n, [0]*n
    for j, col in enumerate(s):
        for i,x in enumerate(col[:j]):
            if not any(x):
                continue
            a,b = field_numerators(x,roots,unit)
            abslo, abshi = max(0,a,-b), max(-a,b)
            for row in (i,j):
                if diag[row][0] <= 0:
                    raise ArithmeticError("nonpositive diagonal lower bound")
                by_row_lo[row] += abslo
                by_row_hi[row] += abshi
                u = -((-abshi * grid)//diag[row][0])
                row_squares[row] += u*u
                support[row] += 1
    # Deficits 1-r_i, bounded directly before rounding onto a common grid.
    deficit = [(Fraction(by_row_lo[i],diag[i][1]),Fraction(by_row_hi[i],diag[i][0])) for i in range(n)]
    worst = max(range(n),key=lambda i:deficit[i][1])
    second = max((i for i in range(n) if i!=worst),key=lambda i:deficit[i][1])
    if deficit[worst][0] <= deficit[second][1]:
        raise ArithmeticError("minimum row not unique at current precision")
    other_upper = max(b for i,(_,b) in enumerate(deficit) if i not in (worst,second))
    if deficit[second][0] <= other_upper:
        raise ArithmeticError("runner-up row not isolated at current precision")
    low,hi = 1-deficit[worst][1], 1-deficit[worst][0]
    if not (worst==23 and Fraction(9999985,10**7)<low<=hi<Fraction(9999987,10**7)):
        raise ArithmeticError("row or authenticated bracket changed")
    def dyadic_out(lo,hi):
        return [(lo*grid).__floor__(), (hi*grid).__ceil__()]
    gap_hi = [dyadic_out(a,b)[1] for a,b in deficit]
    sums = {str(p):sum(t**p for t in gap_hi) for p in (2,4)}
    floors = {p:val < (Fraction(grid,100000)**int(p)) for p,val in sums.items()}
    if not any(floors.values()):
        raise ArithmeticError("aggregate comparison fails floor")
    idx=min(range(n),key=lambda r:diag[r][0])
    if min(diag[r][0] for r in range(n) if r!=idx)<=diag[idx][1]:
        raise ArithmeticError("minimum diagonal not isolated")
    return {"comparison_bits":comparison_bits, "raw_minimum_diagonal_row":idx,
            "raw_minimum_diagonal_outward_integer_interval":[diag[idx][0]//(den*unit),-((-diag[idx][1])//(den*unit))],
            "unique_worst_row":worst, "worst_margin_dyadic_numerators":dyadic_out(low,hi),
            "runner_up_upper_deficit_row":second,
            "runner_up_margin_dyadic_numerators":dyadic_out(1-deficit[second][1],1-deficit[second][0]),
            "sum_of_rounded_up_row_deficit_powers":sums,
            "aggregate_powers_proving_all_rows_above_floor":floors,
            "row_normalized_frobenius_upper_squared_numerator":sum(row_squares),
            "max_offdiagonal_row_support":max(support),
            "global_frobenius_and_support_imply_published_floor": max(support)*sum(row_squares) * 100000**2 < grid**2}
