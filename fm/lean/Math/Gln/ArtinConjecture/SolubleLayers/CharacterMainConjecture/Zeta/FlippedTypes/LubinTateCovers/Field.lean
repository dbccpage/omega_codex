import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.FieldPlace
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {C₀ : Type} [NormedField C₀] [NormedAlgebra (PadicAlgCl p) C₀] {B : P.Boundary p C₀} {d : Type} [Fintype d] [DecidableEq d]
open Z.K
variable {k : Type} [Field k] [NumberField k] {X : CMTypeData k p} (T : FlipDat X B f)

structure Comps (U : Unr p f K₀) where
  j : Bool → Af k →+* K₀
  e_j : ∀ u r x, U.e r (j u x) = padicEmb X.ι (T.τ u r) x
  e_k : ∀ u r (x : k), U.e r (j u (algebraMap k _ x)) = X.ι (T.τ u r x)
  dense : DenseRange fun (x : k) u => j u (algebraMap k _ x)
  idem : ∀ u, j u (idem X.conn) = (if u then 1 else 0) ∧ j u (idem X.connᶜ) = if u then 0 else 1
  box : ∀ cs {n : Type} (x y : n → Af k) (m : ℕ), m ≠ 0 →
    (y ∈ box (T.cm cs 0).mixed x (m : k) ↔ ∀ i u, ‖j u (y i) - j u (x i)‖ ≤ ‖(m : K₀)‖)
  mixed : ∀ cs σ, (∃ w ∈ (T.cm cs 0).mixed, Induces X.ι σ w) ↔ ∃ u r, T.τ u r = σ
  extend : ∀ (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (i : k →+* K) (τ : Emb p K) u r,
    (∀ x, τ (i x) = X.ι (T.τ u r x)) → ∃ φ : K₀ →ₐ[ℚ_[p]] K, ∀ x, φ (j u (algebraMap k _ x)) = i x

theorem Fld.Cyc.comps (hf : 2 ≤ f) (V : Fld.Cyc K₀ f T) : ∃ U : Unr p f K₀, Nonempty (Comps T U) := by
  choose r hr using V.surj
  choose j c ej ek dn id le using V.component
  have i : ∀ u, j u (idem X.conn) = (if u then 1 else 0) ∧ j u (idem X.connᶜ) = if u then 0 else 1 := by simp [id, Fld.pl_mem_conn_iff]
  refine ⟨⟨V.e, (r ·), hr, fun n => (Nat.mod_eq_of_lt (r _).2).symm.trans ((V.eq_iff _ _).1 (hr _)), V.pb.gen, V.root, V.gen,
    V.pb.basis.reindex (finCongr (V.pb.finrank.symm.trans (V.completion true).1)), by simp⟩,
    ⟨⟨j, ej, ek, ?_, i, fun cs n x y m _ => ?_, fun cs σ => ?_, fun K _ _ _ a τ u r h => ?_⟩⟩⟩
  · refine DenseRange.comp (g := fun x u => j u x) (Dense.mono ?_ (DenseRange.piMap dn)) denseRange_algebraMap (continuous_pi c)
    rintro _ ⟨x, rfl⟩
    exact ⟨idem X.conn * algebraMap k _ (x true) + idem X.connᶜ * algebraMap k _ (x false), funext fun u => by cases u <;> simp [i]⟩
  · rw [Fld.mixed_eq T hf]
    refine forall_congr' fun a => Set.forall_mem_range.trans (forall_congr' fun u => (le u (y a - x a) m).symm.trans ?_)
    rw [map_sub, map_natCast, map_natCast]
  · rw [Fld.mixed_eq T hf, Set.exists_range_iff]; exact exists_congr V.induces_iff
  · obtain ⟨φ, hφ⟩ := Fld.exists_lift (V.e r).toRingHom τ.toRingHom fun x => (dn u).induction_on x
      ((Fld.closedEmb τ).isClosed_range.preimage (Fld.closedEmb (V.e r)).continuous) fun y => ⟨a y, (h y).trans (ek u r y).symm⟩
    exact ⟨⟨φ, fun c => τ.injective ((hφ _).trans (by simp))⟩, fun x => τ.injective (((hφ _).trans (ek u r x)).trans (h x).symm)⟩

theorem exists_comps (hf : 2 ≤ f) : ∃ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] E) (U : Unr p f E),
    Nonempty (Comps T U) := by
  obtain ⟨E, h, ⟨U⟩⟩ := Fld.exists_cyc (g := f) T (by omega)
  exact ⟨E, h, U.comps T hf⟩

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
