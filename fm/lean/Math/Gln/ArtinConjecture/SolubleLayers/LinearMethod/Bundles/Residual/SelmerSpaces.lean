import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.GaussPointHypotheses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.LagrangianBlocks
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Charts Function
open scoped SelmerSummand
open Rep (Chain Indep GModel LModel)
open ArtinSoluble.R.Red (marksK baseFieldRows)
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} [X.Principal] {B : D.Layer} {Q Q' : Finset D.Probe} {S : Set (Place p)}
  {κ A : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ]
  [CommRing A] [IsLocalRing A] [Algebra κ A] [Module.Finite κ A] [Algebra (Iwasawa X.Λbar D.Γ) A] [IsScalarTower (Iwasawa X.Λbar D.Γ) κ A]
  (inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ)) (a : Adm B S) {η : B.Gal →* A} {c : Bool × Fin (rK D) → Chain D.K A (ZMod p)}
  {ι : Type} {e : ι → Chain D.K A (ZMod p)} (s : B.Sufficient (⊥ : D.Pt X) Q) {v : Q ⊕ Q → A}
include inj s

theorem finrank_flags : Module.finrank κ (trueFlag X B Q κ true) + Module.finrank κ (trueFlag X B Q κ false) = 2 * Fintype.card (B.Places Q) := by
  have l := s.splits.lined_VΓ κ D.K_le_E fun q _ => (SelmerSummand.gauss inj).simple q
  have h := s.isBundlePoint_tower κ κ (SelmerSummand.gauss inj).ker
  obtain ⟨U, ⟨_, u⟩, -, -, eU, -⟩ := Bundle.local_L l h
  obtain ⟨V, ⟨_, v⟩, -, -, eV, -⟩ := Bundle.local_L ⟨l.odd, Bundle.isBalanced_star l, l.rep, l.new, l.line⟩ h
  have rk {U : Matrix (B.Places Q ⊕ B.Places Q) (B.Places Q) κ} {E : Matrix (B.Places Q) (B.Places Q ⊕ B.Places Q) κ} (e : E * U = 1) : Module.finrank κ (colSpan U) = Fintype.card (B.Places Q) :=
    (LinearMap.finrank_range_of_inj (LeftInverse.injective (g := E.mulVec) fun x => by simp [e])).trans (Module.finrank_fintype_fun_eq_card κ)
  rw [show trueFlag X B Q κ true = colSpan U ⊔ colSpan V by rw [← eU, ← eV]; exact (Bundle.local_sup l h (Bundle.isBalanced_star l)).symm,
    show trueFlag X B Q κ false = colSpan U ⊓ colSpan V by rw [← eU, ← eV]; exact SelmerSummand.strict l h, Submodule.finrank_sup_add_finrank_inf_eq, rk u, rk v, two_mul]

include a

theorem exists_frame (hc : Indep (Iwasawa X.Λbar D.Γ) (rep X η) c) (t : Bool) (N : Mod X Q S η) :
    ∃ (F : Matrix (Q ⊕ Q) Q A) (u : Aˣ), colSpan F = sp X Q S η (fun i => c (t, i)) ∧ (∃ k, IsUnit (pluckerVector₂ F k)) ∧
      ∀ J, N.num (marksK Q) (baseFieldRows A Q) (fun i => c (t, i)) J = u * pluckerVector₂ F (sel J) := by
  have u := (SelmerSummand.gauss inj).map A
  have := IsArtinianRing.of_finite κ A
  exact SelmerSummand.frame (u.lined η a s.splits) (u.point η a s) (fun w m => (SelmerSummand.gauss inj).inv η (a.good w m))
    (u.triv η ((SelmerSummand.tw X η a).rep.mono Set.subset_union_left) a.good) (SelmerSummand.indep_comp hc (Prod.mk_right_injective t)) N

theorem res_mem (h : v ∈ sp X Q S η e) (θ : A →ₗ[κ] κ) : θ ∘ LagrangianSigns.emb η v ∈ trueFlag X B Q κ true := by
  obtain ⟨h, m, e⟩ := h
  exact ((SelmerSummand.gauss inj).map A).res η a s.splits m.1 (fun _ => False.elim) θ e

theorem res_mem_strict (hc : Indep (Iwasawa X.Λbar D.Γ) (rep X η) c) (h : ∀ t, v ∈ sp X Q S η fun i => c (t, i)) (θ : A →ₗ[κ] κ) :
    θ ∘ LagrangianSigns.emb η v ∈ trueFlag X B Q κ false := by
  have u := (SelmerSummand.gauss inj).map A
  obtain ⟨f, ⟨m, -⟩, e⟩ := h true
  have z (i) : Rep.Point.ev (c i) f = 0 := by
    obtain ⟨g, ⟨n, z⟩, e'⟩ := h i.1
    obtain ⟨x, hx⟩ := SelmerSummand.exists_coboundary_add_of_sf_eq (u.lined η a s.splits) (u.point η a s) m n (e.trans e'.symm)
    rw [hx, map_add, Rep.Point.mem_closed.1 (Rep.Point.cycles_le_closed (Rep.Point.mem_cycles_of_indep hc i)), zero_add]
    exact (Submodule.mem_iInf _).1 z i.2
  have σ : Fin (2 * rK D) ≃ Bool × Fin (rK D) := Fintype.equivOfCardEq (by simp)
  exact u.res η a s.splits m ((SelmerSummand.indep_comp hc σ.injective).trivialOn (E := A) ⟨D.p_ne_two, D.K_complex, a.level, a.tame⟩ (SelmerSummand.tw X η a).rep
    (fun w m => by rw [SelmerSummand.rep_base]; exact (u.map _).reg _ (s.inU.noInv w m)) ⟨m.mul, m.cont, m.unr⟩ fun i => (Rep.Point.ev_apply ..).symm.trans (z _)) θ e

theorem drop_mem (le : Q' ⊆ Q) (h : v ∈ sp X Q S η e) (z : ∀ q : Q, q.1 ∉ Q' → v (.inl q) = 0) : LagrangianSigns.rs le v ∈ sp X Q' S η e := by
  obtain ⟨h, m, rfl⟩ := h
  exact ⟨h, ⟨SelmerSummand.drop (((SelmerSummand.gauss inj).map A).lined η a s.splits) m.1 Set.subset_union_left (Bundle.level a.level _).stable
    fun q n => z q fun k => n (.inr (Bundle.mem_primes _ (marksK Q') ⟨q, k⟩)), m.2⟩, by ext (_ | _) <;> rfl⟩

theorem map_mem {A' : Type} [CommRing A'] [IsLocalRing A'] [Algebra κ A'] [Module.Finite κ A'] [Algebra (Iwasawa X.Λbar D.Γ) A'] [IsScalarTower (Iwasawa X.Λbar D.Γ) κ A']
    (f : A →ₐ[κ] A') {B' : D.Layer} {S'} (a' : Adm B' S') (le : S' ⊆ S) {η' : B'.Gal →* A'} (eq : ∀ g, f (η (B.toGal g)) = η' (B'.toGal g))
    (h : v ∈ sp X Q S η e) : f ∘ v ∈ sp X Q S' η' fun i => (e i).map f.toRingHom := by
  obtain ⟨h, ⟨m, z⟩, rfl⟩ := h
  have r := (SelmerSummand.tw X η' a').rep
  have ρ (g i j) : f (rep X η g i j) = rep X η' g i j := by rw [SelmerSummand.rep_apply, SelmerSummand.rep_apply, map_mul, eq, f.map_algebraMap]
  have n : (f ∘ h ·) ∈ (rep X η').cocycles (Iwasawa X.Λbar D.Γ) (S ∪ Lines.primes D.K (marksK Q)) :=
    ⟨fun x y => funext fun i => by simp [m.mul x y, Matrix.mulVec, dotProduct, ρ],
      m.cont.map ((f.restrictScalars (Iwasawa X.Λbar D.Γ)).toLinearMap.compLeft _), fun g k => funext fun i => by simp [m.unr g k]⟩
  refine ⟨_, ⟨SelmerSummand.lower n (r.mono Set.subset_union_left).unr (((SelmerSummand.gauss inj).map A').triv η' (r.mono (le.trans Set.subset_union_left))
    (fun w k => a.good w ⟨k.1.resolve_right (k.2 ∘ .inr), fun l => k.2 (.inl (a'.level.2 l))⟩) _ n), (Submodule.mem_iInf _).2 fun i => ?_⟩, by ext (_ | _) <;> simp⟩
  have := congrArg f ((Submodule.mem_iInf _).1 z i)
  simp only [Rep.Chain.map]
  rw [LinearMap.mem_ker, Rep.Point.ev_apply, Finsupp.sum_mapRange_index (by simp)]
  simpa [Rep.Point.ev_apply, Finsupp.sum, dotProduct] using this

end ArtinSoluble.L.LagrangianBundles.Tr
