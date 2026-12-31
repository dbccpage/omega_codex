import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.SliceData
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Flags
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.MinorsKidaCongruence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Asymmetry
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.Basic
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Function Charts R.Setting
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.Slice D} {L B : D.Layer} {Q Q' : Finset D.Probe} {y : D.Pt X.toSliceRing}

theorem Bottom.bot (hB : B.IsAnticyclotomic₂) (h : B.Sufficient y Q) : Bottom X B Q ⊥ :=
  ⟨hB, .inr fun w hw => or_iff_not_imp_left.2 fun n => harmless_bot.2 (D.isGoodModulus_basePlaces.good w (.inr hw) n), h.anti bot_le⟩

theorem Bottom.case (h : Bottom X B Q y) (s : L.Safe) (k : L.Splits Q) : Case X L Q := ⟨s, k, (h.suff.anti bot_le).of_le le_top⟩
theorem Bottom.self (h : Bottom X B Q y) : Case X B Q := h.case h.isAnticyclotomic.safe h.suff.splits
theorem Case.mono (h : Case X L Q) (s : Q ⊆ Q') (k : L.Splits Q') : Case X L Q' := ⟨h.safe, k, h.suff.mono s (k.mono le_top) fun q _ => simple_bot q⟩

theorem placesInclusion_injective (h : Q ⊆ Q') : Injective (placesInclusion (L := L) h) := fun a b e => by simpa [Prod.ext_iff] using e
theorem mem_range_placesInclusion (h : Q ⊆ Q') (z : L.Places Q') : z ∈ Set.range (placesInclusion h) ↔ z.1.1 ∈ Q :=
  ⟨fun ⟨a, e⟩ => e ▸ a.1.2, fun k => ⟨(⟨_, k⟩, z.2), rfl⟩⟩

theorem equiv_map {A A' : Type} [CommRing A] [CommRing A'] (j : R.Relabel D) (g : A →+* A') (v) : j.equiv B Q A' (g ∘ v) = g ∘ j.equiv B Q A v := by
  ext (k | k) <;> simp [Units.smul_def]

section
variable {κ : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] {x x' : κ}

theorem unitAt_algebraMap {a} (h : a ∉ y.asIdeal) : UnitAt y (algebraMap _ κ a) := ⟨1, y.asIdeal.primeCompl.one_mem, a, h, by simp⟩
theorem UnitAt.mul : UnitAt y x → UnitAt y x' → UnitAt y (x * x')
  | ⟨b, hb, a, ha, e⟩, ⟨b', hb', a', ha', e'⟩ => ⟨b * b', y.2.mul_notMem hb hb', a * a', y.2.mul_notMem ha ha', by simp only [map_mul, ← e, ← e']; ring⟩
theorem UnitAt.pow (h : UnitAt y x) : ∀ n : ℕ, UnitAt y (x ^ n)
  | 0 => by simpa using unitAt_algebraMap (κ := κ) y.asIdeal.primeCompl.one_mem
  | n + 1 => pow_succ x n ▸ (h.pow n).mul h
theorem unitAt_sign (e : ℤˣ) : UnitAt y ((e : ℤ) : κ) := by
  simpa using unitAt_algebraMap (κ := κ) (Ideal.notMem_of_isUnit y.asIdeal (isUnit_sign e))
end

namespace Data
variable [X.Principal] (C : Data X)

instance : CharP C.κ p := charP_of_injective_algebraMap C.inj p

theorem f_inj (y) : Injective (C.f y) := C.i_inj.comp (C.o_inj.comp ((X.reduction D.Γ).spec_injective bot_le))
theorem oy_algebraMap_eq_o (a : Iwasawa X.Λ D.Γ) : C.oy y (algebraMap _ _ a) = C.o (algebraMap _ _ a) := congrArg C.o (AlgHom.commutes _ _)
theorem f_algebraMap (a : Iwasawa X.Λ D.Γ) : C.f y (algebraMap _ _ a) = C.i (C.o (algebraMap _ _ a)) := congrArg C.i (C.oy_algebraMap_eq_o a)
theorem loc_inj (y) : Injective (C.loc y).toRingHom :=
  IsLocalization.injective_of_map_algebraMap_zero (M := y.asIdeal.primeCompl) _ _ fun a e => by
    rw [(map_eq_zero_iff _ C.inj).1 (((C.loc y).commutes a).symm.trans e), map_zero]

theorem rho_apply_eq_loc_reduction (z) : C.ρ (C.oy y z) = C.loc y ((X.reduction D.Γ).red y z) :=
  RingHom.congr_fun ((X.reduction D.Γ).hom_ext y (⊥ : Ideal C.κ) (F := C.ρ.comp (C.oy y)) (G := (C.loc y).toRingHom.comp ((X.reduction D.Γ).red y))
    (by rw [RingHom.comp_apply, C.oy_algebraMap_eq_o, C.ρ_o, Reduction.π_u]; simp) fun a => by
      rw [RingHom.comp_apply, C.oy_algebraMap_eq_o, C.ρ_o, RingHom.comp_apply, Reduction.red_algebraMap]; exact ((C.loc y).commutes _).symm) z

theorem exists_loc {x : C.κ} : RegAt y x → ∃ z, C.loc y z = x
  | ⟨b, hb, a, e⟩ => ⟨IsLocalization.mk' (M := y.asIdeal.primeCompl) _ a ⟨b, hb⟩, (IsLocalization.lift_mk'_spec _ _ _ _).2 e.symm⟩

theorem isUnit_of_loc {z} : UnitAt y (C.loc y z) → IsUnit z
  | ⟨b, _, a, ha, e⟩ => isUnit_of_mul_isUnit_right (x := algebraMap _ _ b) (by
    rw [show algebraMap _ _ b * z = algebraMap _ _ a from C.loc_inj y (by simpa using e)]
    exact IsLocalization.map_units (M := y.asIdeal.primeCompl) _ ⟨a, ha⟩)

theorem ne_zero {x : C.κ} (h : UnitAt y x) : x ≠ 0 := fun e => (C.isUnit_of_loc (y := y) (z := 0) (by rwa [map_zero, ← e])).ne_zero rfl

theorem exists_reduction_lay_ne_zero (h : Case X L Q) (t) : ∃ J, C.ρ (C.F.lay L Q t J) ≠ 0 := by
  have b := Bottom.bot Layer.isAnticyclotomic_top h.suff
  obtain ⟨w, tr, -⟩ := C.residual.truth
  obtain ⟨x, -, n⟩ := (tr b.1 b.3).ne_zero t Q subset_rfl b.3
  obtain ⟨J, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  obtain ⟨c, u, e⟩ := C.residual.kida b.1 b.2 b.3 (R.Cube.mem_layers_bot.2 ⟨le_top, h.splits⟩) h.safe
  have u := mul_ne_zero_iff.1 (C.ne_zero u)
  exact ⟨_, (e t J).trans_ne (mul_ne_zero (t.rec u.2 u.1) (pow_ne_zero _ (left_ne_zero_of_mul n)))⟩

theorem solvesκ (s : L.Safe) (k : L.Splits Q) : Solves L Q (C.F.map C.ρ) C.lam C.wκ :=
  (C.solves s k).specialise C.i_inj C.ρ fun _ h => (C.solves s (k.subset h)).pluck

theorem goodκ (h : Case X L Q) : Good L Q (C.F.map C.ρ) C.lam C.wκ :=
  ⟨C.solvesκ h.1 h.2, fun t => (C.exists_reduction_lay_ne_zero h t).elim fun J n => ne_iff.2 ⟨_, ((C.solvesκ h.1 h.2).form t J).trans_ne n⟩,
    fun _ s => (C.solvesκ h.1 (h.2.subset s)).pluck⟩

theorem i_ne {x} (h : C.ρ x ≠ 0) : C.i x ≠ 0 := (map_ne_zero_iff _ C.i_inj).2 (ne_zero_of_map h)

theorem good (h : Case X L Q) : Good L Q (C.F.map C.i) C.lam C.wK :=
  ⟨C.solves h.1 h.2, fun t => ne_iff.2 ((ne_iff.1 ((C.goodκ h).ne t)).imp fun _ => C.i_ne), fun _ s => (C.solves h.1 (h.2.subset s)).pluck⟩

theorem exists_factor (s : Q ⊆ Q') (k : X.SafeAt L Q' y) : ∃ c, (X.reduction D.Γ).π c ∉ y.asIdeal ∧ C.i (C.o (algebraMap _ _ c)) ≠ 0 ∧
    ∀ t J, C.wK L Q' t (sel (Finset.image (placesInclusion s) J)) = C.i (C.o (algebraMap _ _ c)) * C.wK L Q t (sel J) := by
  obtain ⟨c, u, e⟩ := C.drops s k
  refine ⟨c, u, C.i_ne (C.ρ_o c ▸ C.ne_zero (unitAt_algebraMap u)), fun t J => ?_⟩
  rw [wK, (C.solves k.1 k.2).form, (C.solves k.1 (k.2.subset s)).form]
  exact (congrArg C.i (e t J)).trans (map_mul ..)

theorem drop (h : Case X L Q) (s : Q ⊆ Q') (k : L.Splits Q') (t) : ∀ v ∈ space (C.wK L Q' t),
    (∀ z : L.Places Q', z.1.1 ∉ Q → v (.inl z) = 0) → v ∘ two (placesInclusion s) ∈ space (C.wK L Q t) := by
  obtain ⟨c, -, n, e⟩ := C.exists_factor s ⟨h.1, k, memOpenSet_bot, fun q _ => simple_bot q⟩
  exact (C.solves h.1 k).drop t Q s ((C.good h).ne t) (((C.good h).exists_ne t).imp fun J m => (e t J).trans_ne (mul_ne_zero n m))

theorem exists_ext (h : Case X L Q) (s : Q ⊆ Q') (k : X.SafeAt L Q' y) {Y} (hY : Fits L.r Y) : ∃ c, (X.reduction D.Γ).π c ∉ y.asIdeal ∧
    ∃ Y', Fits L.r Y' ∧ ∀ a, ∃ a', tensor (C.w L Q') Y' a' = C.o (algebraMap _ _ c) * tensor (C.w L Q) Y a ∧
      ∀ b k, zone Y' a' b k ↔ zone Y (two (placesInclusion s) ∘ a) b k ∨ ∃ z ∉ Set.range (placesInclusion s), .inl z = k := by
  obtain ⟨c, u, n, e⟩ := C.exists_factor s k
  obtain ⟨Y', f, x⟩ := tensor_ext (C.good h).pluck (C.solves k.1 k.2).pluck (placesInclusion_injective s) n (C.good h).exists_ne e
    (by simpa only [mem_range_placesInclusion] using C.drop h s k.2) hY
  refine ⟨c ^ 2, by rw [map_pow]; exact y.asIdeal.primeCompl.pow_mem u 2, Y', f, fun a => (x a).imp fun a' x => ⟨C.i_inj ?_, x.2⟩⟩
  have := x.1
  rw [tensor_map, tensor_map] at this
  simpa only [map_mul, map_pow, comp_apply] using this

theorem exists_j : ∃ j : R.Relabel D, j.lam = C.lam ∧ ∀ {B Q y}, Bottom X B Q y →
    (∀ b v, v ∈ flag (C.wκ B Q) b ↔ j.equiv B Q _ v ∈ trueFlag X.toSliceRing B Q C.κ b) ∧
    ∃ Y, Fits B.r Y ∧ (∀ a, ∃ z, C.loc y z = tensor (C.wκ B Q) Y a) ∧ ∃ a, UnitAt y (tensor (C.wκ B Q) Y a) := by
  obtain ⟨w, tr, snd⟩ := C.residual.truth
  obtain ⟨j, l, hj⟩ := exists_relabel (w := C.wκ) C.inj tr fun a s => ⟨C.solvesκ a.safe s, fun t _ _ => (C.solves a.safe s).hasBlock C.i_inj C.ρ a.abelian t⟩
  refine ⟨j, l, fun {B Q y} h => ?_⟩
  choose e he using hj h.1 (h.3.anti bot_le)
  constructor
  · intro b v
    rw [← (tr h.1 (h.3.anti bot_le)).flag, flag_eq_map (w := C.wκ B Q) (w' := w B Q) (f := (j.equiv B Q C.κ).toLinearMap) (LinearEquiv.injective _),
      Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    intro t
    rw [R.Relabel.equiv, ← SignedPerm.space_vec, he, ← SignedPerm.space_unit_mul (isUnit_sign (e t)).unit (w B Q t)]
    congr 1; ext; simp [Units.smul_def]
  obtain ⟨Y, f, reg, a, u⟩ := snd h.1 h.2 h.3
  have eq : (fun t => monomialTensorAction (j.perm B Q) (fun k => ((j.signs B Q k : ℤ) : C.κ)) (C.wκ B Q t)) = fun t => ((e t : ℤ) : C.κ) • w B Q t := by
    ext t a; simpa [monomialTensorAction, SignedPerm.vec, Units.smul_def] using congrFun (he t) a
  have key (a) : ∃ u : ℤˣ, tensor (C.wκ B Q) Y (j.perm B Q ∘ a) = (u : ℤ) * tensor (w B Q) Y a := by
    have x := congr(tensor $eq Y a)
    rw [tensor_monomialTensorAction, tensor_smul] at x
    have s := sign_mul_self (R := C.κ) (∏ i, j.signs B Q (a i))
    refine ⟨(∏ i, j.signs B Q (a i)) * (e true * e false), ?_⟩
    push_cast at s ⊢
    rw [mul_assoc, ← smul_eq_mul _ (tensor _ _ _), ← Pi.smul_apply, ← x, monomialTensorAction, ← mul_assoc, s, one_mul]
  choose s hs using key
  refine ⟨Y, f, (j.perm B Q).surjective.comp_left.forall.2 fun a => ?_, _, (hs a).symm ▸ (unitAt_sign _).mul u⟩
  obtain ⟨z, hz⟩ := C.exists_loc (reg a)
  exact ⟨(s a : ℤ) * z, by rw [hs, map_mul, hz, map_intCast]⟩

def j : R.Relabel D := C.exists_j.choose

theorem j_lam : C.j.lam = C.lam := C.exists_j.choose_spec.1

theorem mem_flagκ (h : Bottom X B Q y) (b v) : v ∈ flag (C.wκ B Q) b ↔ C.j.equiv B Q _ v ∈ trueFlag X.toSliceRing B Q C.κ b :=
  (C.exists_j.choose_spec.2 h).1 b v

theorem sound (h : Bottom X B Q y) : ∃ Y, Fits B.r Y ∧ (∀ a, ∃ z, C.loc y z = tensor (C.wκ B Q) Y a) ∧ ∃ a, UnitAt y (tensor (C.wκ B Q) Y a) :=
  (C.exists_j.choose_spec.2 h).2

theorem mem_cut_iff (h : Bottom X B Q y) {Y} (hY : Fits B.r Y) {Ω} {c : C.κ} (hc : c ≠ 0) (e : tensor (C.wκ B Q) Y = c • ((C.loc y).toRingHom ∘ Ω))
    {a} (u : IsUnit (Ω a)) {A : Type} [CommRing A] [IsLocalRing A] [Algebra (Iwasawa X.Λbar D.Γ) A] (g : _ →ₐ[Iwasawa X.Λbar D.Γ] A) (b v) :
    v ∈ cut Y (g.toRingHom ∘ Ω) a b ↔ C.j.equiv B Q _ v ∈ trueFlag X.toSliceRing B Q A b := by
  obtain ⟨E, idem, hE⟩ := exists_projector h.suff b
  have G := C.goodκ h.self
  have mv {A : Type} [CommRing A] [Algebra (Iwasawa X.Λbar D.Γ) A] (g : Localization.AtPrime y.asIdeal →ₐ[Iwasawa X.Λbar D.Γ] A) (v) :
    E.map g *ᵥ (g.toRingHom ∘ v) = g.toRingHom ∘ (E *ᵥ v) := funext fun i => (g.toRingHom.map_mulVec E v i).symm
  have base (v) : v ∈ cut Y Ω a b ↔ E *ᵥ C.j.equiv B Q _ v = C.j.equiv B Q _ v := by
    rw [← map_mem_cut_iff (C.loc_inj y), ← cut_smul hc.isUnit, ← e, ← flag_eq_cut G.vec G.rank hY (by rw [e]; exact mul_ne_zero hc (u.map _).ne_zero),
      C.mem_flagκ h, hE _ (C.loc y), equiv_map, mv, (C.loc_inj y).comp_left.eq_iff]
  have alt : Alt Y Ω := fun a i j n x z => (map_eq_zero_iff _ (C.loc_inj y)).1
    ((mul_eq_zero.1 ((congrFun e a).symm.trans (alt_tensor G.vec Y a i j n x z))).resolve_left hc)
  constructor
  · refine fun m => cut_le (W := (trueFlag X.toSliceRing B Q A b).comap (C.j.equiv B Q A).toLinearMap) (Ω := g.toRingHom ∘ Ω) (u.map _) (fun i hi => ?_) m
    change C.j.equiv B Q A (g.toRingHom ∘ fun k => Ω (update a i k)) ∈ trueFlag X.toSliceRing B Q A b
    rw [hE _ g, equiv_map, mv, (base _).1 (hi ▸ alt.col_mem a i)]
  intro m
  suffices le : LinearMap.range (E.map g).mulVecLin ≤ (cut Y (g.toRingHom ∘ Ω) a b).map (C.j.equiv B Q A).toLinearMap by
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using le ⟨_, (hE _ g _).1 m⟩
  rw [Matrix.range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
  intro k
  obtain ⟨x, hx⟩ := (C.j.equiv B Q _).surjective (E.col k)
  exact ⟨_, map_mem_cut g.toRingHom ((base x).2 (by rw [hx]; exact congr(($idem).col k))), (equiv_map ..).trans (by rw [hx]; rfl)⟩

end Data
end ArtinSoluble.L.LagrangianBundles
