# Opposition to G26

AuthorityEffect: None. This note tries to break the §19.11 packet. It does not grant Tsirelson attainment or Born uniqueness.

Reader 2's `prose.md` and `math.md` were not on disk. The attack is against the brief and against the files that were present: `Witness.lean` and `example.py` in this directory.

## What was filed

`Witness.lean` stores numerator tuples `section1911 = (4, 4, 4, -2)` and `q2 = (3, 3, 4, -4)`. The sum theorem is the cleared integer equation `(4 + 4 + 4 - (-2)) * 5 = 14 * 5`. The inequality theorem is `section1911 ≠ q2`. The header says no Pauli product is formed.

`example.py` builds the rational rows `(4/5, 4/5, 4/5, -2/5)` and `(3/5, 3/5, 4/5, -4/5)`, asserts the signed sum of the first row equals `14/5`, and asserts the rows differ.

The monograph sentence being arithmetized is `C:\Users\a343o\source\repos\omega_codex_1\atlas\archive\001_witnessed_difference_programme\witnessed_difference_programme.md` lines 7880–7886.

## Attacks

1. **The Lean theorem does not contain the rational `14/5`.** Both sides of `g26_section1911_sum` equal `70`. It shows the numerator combination times `5` equals `14 * 5`. Canceling the positive factor `5` yields numerator `14`, and the Python file is what states the rational sum. A reading that says the Lean statement itself is the rational equality `4/5 + 4/5 + 4/5 - (-2/5) = 14/5` is stronger than the theorem. The arithmetic is not broken: `4 + 4 + 4 + 2 = 14`. The over-reading of the theorem's type is.

2. **Shared third component.** The third numerators are both `4`, so the third correlators are both `4/5`. The theorem `section1911 ≠ q2` is still true because the first numerators are `4` and `3`. The stronger sentence "all four coordinates differ" is false. The filed `≠` does not say that, and it must not be glossed that way.

3. **The mixture weight `3/5` is not the Q2 correlator `3/5`.** Lines 7883–7884 describe the fixture as `3/5` of the PR box, `1/5` of the shared-bit model `a = b`, and `1/5` of uniform noise. Endpoint correlators: PR `(1, 1, 1, -1)`, shared-bit `(1, 1, 1, 1)`, noise `(0, 0, 0, 0)`. The mixture's first component is `(3/5)*1 + (1/5)*1 + (1/5)*0 = 4/5`, not `3/5`. The fourth is `(3/5)*(-1) + (1/5)*(1) = -2/5`. The scores mix as `(3/5)*4 + (1/5)*2 + (1/5)*0 = 14/5`. This is arithmetic on the monograph's mixture weights. It is not a Hilbert product. It blocks reading the shared numeral `3/5` as one correlator, and it blocks reading the mixture as the Q2 row.

4. **Tsirelson attainment does not follow from the sum.** The same monograph lines say a value below `2√2` does not by itself place the model in the quantum set. The filed packet never mentions `2√2`. If a later sentence treats this `14/5` as attainment, that sentence is the kill, not a corollary of `14 = 14`. Attainment would be a model whose combination equals `2√2`. A rational strictly described as `14/5` is not that equality. The path note at lines 49–51 says the §19.11 fixture does not establish a Hilbert realization just by lying below `2√2`.

5. **Born uniqueness does not follow from the sum.** A CHSH combination is not a selection of `tr(ρ E)`. The Q2 note, lines 36–46, already says its own trace pairing is supplied and is not selected by normalization. The §19.11 fixture is a nonsignalling mixture, not a uniqueness theorem. `WDP-CH19-N01` at monograph lines 7616–7616 says Born-quadratic uniqueness is not proved. Nothing in `Witness.lean` or `example.py` selects a readout rule.

6. **No Hilbert product was multiplied in this packet.** The monograph does not derive `(4/5, 4/5, 4/5, -2/5)` from `Z` and `X`. The filed code adds numerators. A comment or a later prose sentence that says "the Hilbert model of §19.11 attains `14/5`" would claim a product this packet did not form. That sentence should be refused. The arithmetic sum can stay.

## What still stands

The numerator sum `4 + 4 + 4 - (-2) = 14`, the rational sum `14/5` in the Python file, and the ordered-tuple inequality against `(3, 3, 4, -4)` are not broken. The rows share a sum and share one coordinate, and they are still different rows.

## Readings that fall

- "`14/5` attains Tsirelson's `2√2`." The packet does not state that equality, and the monograph refuses the quantum-set reading of a value below the bound.
- "`14/5` selects the Born rule." A mixture of three nonsignalling fixtures is not a uniqueness theorem.
- "The §19.11 row is the Q2 row." The first components `4/5` and `3/5` differ.
- "Every coordinate differs." The third components agree.
