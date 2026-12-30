import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part08
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Filter Topology Module Matrix Function Multiplicative ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries mem_Zc_iff_continuous_cocycle)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p} {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] {α : E →* MulAut Y.Q} (ca : Continuous fun z : E × Y.Q => α z.1 z.2) {U : OpenSubgroup Y.Q} {h : ℕ} {τ : U.toSubgroup →* Multiplicative (PadicIntLattice₂ p h)}
include ca

theorem eventually_mul_inv_mem_openSubgroup_atEveryPrime (O : OpenSubgroup Y.Q) : ∀ᶠ e in 𝓝 1, ∀ y, α e y * y⁻¹ ∈ O := by
  simpa using isCompact_univ.eventually_forall_of_forall_eventually (P := fun e y => α e y * y⁻¹ ∈ O) fun y _ => (ca.mul continuous_snd.inv).continuousAt.eventually_mem (O.isOpen.mem_nhds (by simp))

theorem exists_continuous_restrict_openSubgroup_atEveryPrime {e} (o : ∀ y ∈ U, α e y ∈ U) : ∃ k : U.toSubgroup →* U.toSubgroup, Continuous k ∧ ∀ y, k y = α e y :=
  ⟨((α e).toMonoidHom.comp U.toSubgroup.subtype).codRestrict U.toSubgroup fun y => o y y.2, ((ca.comp (.prodMk_right e)).comp continuous_subtype_val).subtype_mk _, fun _ => rfl⟩
variable (cj : MulAut.conj.range ≤ α.range) (kw : Kw p α) (fu : M.LayerFramesAtEveryPrime)
include cj kw fu

theorem exists_subgroup_mem_of_conj_stable_atEveryPrime (c : Continuous τ) (s : Surjective τ) (k : IsStableNearOne α τ ⊥) : ∃ G, PreservesDisc α G τ ∧ ∀ e u, α e = MulAut.conj u → (∀ v, v = u ∨ v = u⁻¹ → ∀ y : U.toSubgroup, ∃ z : U.toSubgroup, z = v * y * v⁻¹ ∧ (τ y = 1 → τ z = 1)) → e ∈ G := by
  obtain ⟨G, pp, le⟩ := (fu p Y E α ca cj kw).1
  let M : Submonoid E := ⟨⟨{e | ∀ y : U.toSubgroup, ∃ z : U.toSubgroup, z = α e y ∧ (τ y = 1 → τ z = 1)}, fun s t y => let ⟨z, a, b⟩ := t y; let ⟨w, c, d⟩ := s z; ⟨w, by simp [c, a], d ∘ b⟩⟩, fun y => ⟨y, by simp, id⟩⟩
  have n : ∀ᶠ e in 𝓝 1, e ∈ M := ((eventually_mul_inv_mem_openSubgroup_atEveryPrime ca U).and k).mono fun e o y => ⟨⟨_, by simpa using mul_mem (o.1 y) y.2⟩, rfl, o.2 y _ rfl⟩
  let H : Subgroup E := ⟨⟨⟨{e | e ∈ M ∧ e⁻¹ ∈ M}, fun s t => ⟨mul_mem s.1 t.1, mul_inv_rev (G := E) _ _ ▸ mul_mem t.2 s.2⟩⟩, by simp⟩, fun s => ⟨s.2, (inv_inv (G := E) _).symm ▸ s.1⟩⟩
  let G' := G ⊓ ⟨H, H.isOpen_of_mem_nhds (n.and ((continuous_inv.tendsto' 1 1 inv_one).eventually n))⟩
  refine ⟨G', ⟨c, s, fun O o => ?_, fun e m => m.2.1⟩, fun e u a b => ⟨le ⟨u, a.symm⟩, by simpa [M, a] using b u (.inl rfl), by simpa [M, a] using b _ (.inr rfl)⟩⟩
  obtain ⟨k, i⟩ := pp ⟨(O.toSubgroup.map G'.toSubgroup.subtype).subgroupOf _, (G'.isOpen.isOpenMap_subtype_val _ O.isOpen).preimage continuous_subtype_val⟩ fun e (m : α e = 1) => ⟨⟨e, e.2, by simp [M, m], by simp [M, m]⟩, o m, rfl⟩
  refine ((Nat.dvd_prime_pow hp.out).1 ⟨G'.toSubgroup.relIndex G, i.symm.trans (Eq.trans (Subgroup.relIndex_mul_relIndex _ G'.toSubgroup _ (Subgroup.map_subtype_le _) inf_le_left).symm ?_)⟩).imp fun _ => And.right
  rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]

theorem simple_on_open_subgroups_of_no_stable_module_atEveryPrime (ls : M.SimpleAtGeneralPointsAtEveryPrime) {G} (dc : PreservesDisc α G τ) {g} (e : g = U.toSubgroup.index * (Y.g - 1)) (l : 13 ≤ h) (l' : (2 * g) ^ 2 < 2 * (h - 2) ^ 2) (nm : ∀ (W : GermWeightData p G.toSubgroup) (X : FdAtEveryPrime p W) (φ : X.U.Q ≃ₜ* U.toSubgroup) (i : X.h = h), X.U.g = g + 1 →
    (∀ y, (X.τ y).toAdd = (τ (φ y)).toAdd ∘ Fin.cast i ∧ ∀ e, (φ (X.α e y) : Y.Q) = α e (φ y)) → HasNoStableSaturatedModuleAtEveryPrime X) : VirtuallySolubleAction.HoldsOffFinitelyManyWalls τ.ker 1 (IsSimpleOnOpenSubgroups₂ (p := p) α U.toSubgroup) := by
  classical
  obtain ⟨W, X, φ, rfl, a, b, c, k, si⟩ := (fu p Y E α ca cj kw).2 G U h τ dc (by omega)
  have := X.U.sf.1
  have : CompactSpace G.toSubgroup := isCompact_iff_compactSpace.1 G.isClosed.isCompact
  have : MeasureValuedCocycles.Pf G.toSubgroup := {}
  obtain ⟨S, s, r⟩ := ls p _ W X a b l (by rwa [show _ - 2 = 2 * g by omega]) (nm W X φ rfl (by omega) k)
  have t : ∀ y, X.τ y = τ (φ y) := fun y => (k y).1
  exact ⟨S.image φ, Finset.forall_mem_image.2 fun y m o => s y m ((t y).trans o), fun ψ c u v => (si ψ).2 (r _ (c.comp_continuous φ.continuous) (fun y m => u _ ((t y).symm.trans m)) fun y m => v _ (Finset.mem_image_of_mem _ m))⟩

omit ca cj kw in
theorem planeOfSimplePoints_of_atEveryPrime (qt : SaturatedLatticeQuotients) (pl : IsotropicPlaneStatement) (ta : TAAtEveryPrime) (ls : M.SimpleAtGeneralPointsAtEveryPrime) (w6 : M.W6AtEveryPrime) (fl : NonsimplePointsAtEveryPrime) : PlaneOfSimplePointsAtEveryPrime := by
  intro p _ Y U g x o sf E _ _ _ α ca cj kw g7
  obtain ⟨U, rfl⟩ : ∃ V : OpenSubgroup Y.Q, V.toSubgroup = U := ⟨⟨U, o⟩, rfl⟩
  obtain ⟨-, eg, bj, ex⟩ := ta p Y _ g x U.isOpen sf
  obtain ⟨h, τ, c, s, k, sp, e⟩ := ex _ subset_rfl
  have cl : ∀ {k} (L : PadicIntLattice₂ p h →ₗ[ℤ_[p]] PadicIntLattice₂ p k), Continuous (L.toAddMonoidHom.toMultiplicative.comp τ) := fun L => continuous_ofAdd.comp (L.continuous_on_pi.comp (continuous_toAdd.comp c))
  replace e := e rfl
  obtain ⟨G, dc, -⟩ := exists_subgroup_mem_of_conj_stable_atEveryPrime ca cj kw fu c s ((eventually_mul_inv_mem_openSubgroup_atEveryPrime ca U).mono fun a b y z u v => (k z).2 fun l m => by
    obtain ⟨j, d, f⟩ := exists_continuous_restrict_openSubgroup_atEveryPrime ca (U := U) fun y m => by simpa using mul_mem (b y) m
    exact (Subtype.ext ((f y).trans u.symm) : j y = z) ▸ (k y).1 v (l ∘ j) (mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp d, by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩))
  obtain ⟨S, d, T, t, r⟩ := fl p Y E α ca cj kw G U h τ (by omega) dc
  obtain ⟨L, fi, m⟩ := pl p h g _ T sf.1 e sp fun B m => not_lt.1 fun n => by
    obtain ⟨j, l, L, a, b⟩ : ∃ j, h ≤ j + 1 ∧ ∃ L : _ →ₗ[ℤ_[p]] PadicIntLattice₂ p j, Surjective L ∧ L.ker = B := ⟨_, le_tsub_add.trans (Nat.add_le_add_left (Nat.le_of_lt_succ n) _), qt p h B (t B m).1⟩
    subst b
    obtain ⟨G, dc, -⟩ := exists_subgroup_mem_of_conj_stable_atEveryPrime (τ := L.toAddMonoidHom.toMultiplicative.comp τ) ca cj kw fu (cl L) (a.comp s) (t _ m).2.1
    refine (t _ m).2.2 (simple_on_open_subgroups_of_no_stable_module_atEveryPrime ca cj kw fu ls dc eg (by omega) ?_ fun W X _ i j _ => w6 p _ W X (by omega))
    obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' g7
    exact lt_of_lt_of_le (by rw [show g + 7 - 1 = g + 6 from rfl]; nlinarith) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show 2 * g + 11 ≤ _ by omega) 2))
  exact (exists_gd_imp_of_ker_le s (fun ψ c => (bj ψ c).1.injOn) fi r).elim fun S o => o.elim fun d o => ⟨_, S, d, ⟨cl L, fi.1.comp s, m⟩, o⟩

end ProPGrothendieck.MonodromyTensorLemmas.P
