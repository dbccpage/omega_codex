import Game.Levels.MPS.L01_Rotate
import Game.Levels.MPS.L02_Gauge
import Game.Levels.MPS.L03_GaugeAmp
import Game.Levels.MPS.L04_Uniform
import Game.Levels.MPS.L05_GHZ
import Game.Levels.MPS.L06_Canonical
import Game.Levels.MPS.L07_Double
import Game.Levels.MPS.L08_Step
import Game.Levels.MPS.L09_Transfer
import Game.Levels.MPS.L10_Norm

World "MPS"
Title "Matrix Product State World I"

Introduction "
A state of a chain of $n$ sites has $d^n$ amplitudes. A matrix product state writes each
amplitude as the trace of a product of matrices, one for each site. When the same `d` matrices of a
fixed size $D \\times D$ are used at every site, their $dD^2$ entries describe the state
for every $n$.

In this world the same matrices are used at every site of a ring. You will prove that
the amplitudes are translation invariant, that a change of gauge of the matrices leaves
the state unchanged, what the canonical form means, and that the squared norm of the state
is the trace of a power of its transfer matrix.

Matrix Product State World II continues from here: it turns from single amplitudes to the
whole state, as a vector.
"
