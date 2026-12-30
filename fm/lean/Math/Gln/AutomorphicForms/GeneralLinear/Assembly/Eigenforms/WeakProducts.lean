import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Filter RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground

theorem multiset_tensor_eq_ten (a b : Multiset ℂ) : tensor a b = ten a b := by
  change (a.bind fun z => b.map (Prod.mk z)).map _ = _
  simp only [Multiset.map_bind, Multiset.map_map, ten]
  rfl

theorem rep_of_eigen (F : Frame) (toE : ToE) (f : Form ℚ) (hf : Eigen f) :
    ∃ a, (∀ᶠ v in cofinite, Sat v f.φ (a v)) ∧ F.Rep a := by
  have hfin : {v | ¬ ∃ a, Sat v f.φ a}.Finite := hf
  have : ∀ v, ∃ a, v ∉ hfin.toFinset → Sat v f.φ a := fun v => by
    by_cases h : ∃ a, Sat v f.φ a
    · exact h.imp fun _ h _ => h
    · exact ⟨0, fun h' => absurd (hfin.mem_toFinset.2 h) h'⟩
  choose a ha using this
  obtain ⟨E, hE⟩ := toE f _ a ha
  obtain ⟨ρ, hρ, -⟩ := F.cover f.n f.pos E
  have hS := hfin.toFinset.eventually_cofinite_notMem
  exact ⟨a, hS.mono ha, F.rep a ⟨_, ρ, (hS.and hρ).mono fun v ⟨hv, _, h⟩ u hu => (h u hu).trans (hE v hv)⟩⟩

theorem weak_products_over_rat : WeakProductsOverRat := by
  intro F toE ofE c d hc hd
  obtain ⟨a, ha, ra⟩ := rep_of_eigen F toE c hc
  obtain ⟨b, hb, rb⟩ := rep_of_eigen F toE d hd
  obtain ⟨l, hl⟩ := F.forms _ (F.rep_tensor a b ra rb)
  have : ∀ π, ∃ g : Form ℚ, ∀ᶠ v : Pl ℚ in cofinite, Sat v g.φ (F.α π (Ideal.absNorm v.asIdeal)) := fun π => by
    obtain ⟨n, hn, E, hE⟩ := F.realised π
    obtain ⟨g, hg⟩ := ofE n hn E
    exact ⟨g, (E.S.eventually_cofinite_notMem.and hE).mono fun v ⟨hv, h⟩ => h ▸ hg v hv⟩
  choose g hg using this
  induction l using Quotient.inductionOn with
  | h L =>
  refine ⟨⟨L.length, fun i => g L[i], fun _ => 0⟩, ?_⟩
  have hall := eventually_all.2 fun i : Fin L.length => hg L[i]
  refine (ha.and (hb.and (hl.and hall))).mono fun v ⟨h1, h2, h3, h4⟩ => ⟨_, _, h1, h2, _, h4, ?_⟩
  rw [← multiset_tensor_eq_ten, h3]
  simp only [neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
  refine Eq.trans ?_ (Fin.sum_univ_fun_getElem L fun π => F.α π (Ideal.absNorm v.asIdeal)).symm
  simp [Multiset.bind, Multiset.join]

end GeneralLinearForms.LanglandsGroupStatements
