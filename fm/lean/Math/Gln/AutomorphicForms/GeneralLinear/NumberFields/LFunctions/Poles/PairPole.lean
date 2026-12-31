import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.PairPoleStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.CompleteLFunction

open NumberField Filter RamanujanSelberg Matrix Complex
open ModelCorollaries.Statement (Rep HasSharpMean Corresponds InHalfPlane fixed mat)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem pairPole_of (e : End) (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : PairPole K := fun f g S a b hf hg => by
  obtain ⟨T, ⟨P, -⟩, c, o⟩ := ((e.2 t).2 K).pairs a b ⟨f, S, hf⟩ ⟨g, S, hg⟩
  obtain ⟨F, h, ord⟩ := P.order S fun v hv z hz => by
    simp only [ten, Multiset.mem_bind, Multiset.mem_map] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    rw [norm_mul, (GeneralLinearForms.main.1.2 K).1 f v _ (hf v hv) x hx, (GeneralLinearForms.main.1.2 K).1 g v _ (hg v hv) y hy, mul_one]
  refine ⟨F, h.2, fun s hs => by simpa only [CompleteLFunctionPoles.factor_eq] using h.1 s hs, ?_⟩
  have o := o 0
  have ord := ord 0
  simp only [expImaginary_zero_left, mul_one] at o
  simp only [ofReal_zero, zero_mul, add_zero] at ord
  rw [ord]
  split_ifs with k
  · rw [le_antisymm ((Multiset.count_le_card 0 T).trans c) (Multiset.one_le_count_iff_mem.2 (o.2 k))]; rfl
  · rw [Multiset.count_eq_zero.2 (mt o.1 k)]; rfl

end GeneralLinearForms.Link.LFunctionPoles₂
