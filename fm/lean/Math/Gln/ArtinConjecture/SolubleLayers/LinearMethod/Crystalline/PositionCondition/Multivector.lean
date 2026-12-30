import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.CleanTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ContinuousCocycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.GaloisNormalisedCocycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks

noncomputable section
open Function

namespace ArtinSoluble.L.Crys.PositionCondition
open Matrix Tate Lines

variable {p : ℕ} [Fact p.Prime] {C A ν n : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (X : Geo S) {R ι : Type} [NormedCommRing R] [NormedAlgebra C R] [IsUltrametricDist R] [NormOneClass R] [Fintype ι] [DecidableEq ι]
  {χ : S.X} {Q : n → Marked p} {e : ι → Ω S} {x : S.Pos A}

local notation "𝐫" => IsJet.r (C := C) (A := A)

def flat : S.V R ≃ₗ[R] Ω S → R := ⟨⟨⟨fun w ω => w ω.1 ω.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun y b g => y ⟨b, g⟩, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem flat_apply (w : S.V R) (ω) : flat w ω = w ω.1 ω.2 := rfl

structure IsAt (ψ : Λ' X →+* R) (f : X.Λ →+* R) (χ : S.X) : Prop where
  point : IsPoint ψ
  comp : ψ.comp (algebraMap _ _) = f
  eq : ∀ g, X.univ.map ψ g = X.tw f χ g

theorem atA (χ) : IsAt X (evA X χ) X.ι χ := ⟨X.point.isPoint_evHom χ, evA_comp X χ, univ_A X χ⟩

theorem atC (χ) : IsAt X (evC X χ) X.ι₀ χ := ⟨let ⟨M, ρ, a, b, c⟩ := (atA X χ).point
  ⟨M, ρ, a, b, fun k x m => (AlgHom.norm_apply_le_self 𝐫 _).trans (c k x m)⟩, evC_comp X χ, univ_C X χ⟩

variable {X}

namespace IsAt
variable {ψ : Λ' X →+* R} {f : X.Λ →+* R} (a : IsAt X ψ f χ)
include a

theorem sel {y : S.Slot → S.V R} {h} : X.IsSelmerCocycle f χ Q y h ↔ Has X ψ Q (flat ∘ y) h := by
  let _ := ψ.toAlgebra
  have : h ∈ Coc X ψ Q ↔ (_ ∧ ∀ x y, _ = _ + X.univ.map ψ x *ᵥ h y) ∧ _ :=
    ((AtPoint.base a.point (univ_rep X)).mono Set.subset_union_left).mem_cocycles X.complex (Bundle.level X.level Q)
  rw [Has, this, Set.range_comp, Submodule.span_image_linearEquiv]
  simp only [Submodule.mem_map, exists_exists_and_eq_and, Cls, cobd_apply, MatRep.lin_apply, a.eq, funext_iff (f := decs X h _ _)]
  exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.3⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem tied {y : S.Slot → S.V R} {d} : X.Tied f χ Q y d ↔ IsMultipleOfMinors X ψ Q (flat ∘ y) d := by simp only [Geo.Tied, IsMultipleOfMinors, a.sel, rws, a.comp]

theorem lc {y} : y ∈ LocalCohomologyAboveP X ψ ↔ ∀ u, part u y ∈ Blk.cocycles (X.tw f χ ∘ X.dec u) ∧ part u y (S.base u) = 0 := by
  let _ := ψ.toAlgebra
  refine (mem_Lc X ψ).trans (forall_congr' fun u => and_congr_left' ?_)
  obtain ⟨h, e⟩ : ∃ h : _ → _, part u y = fun g => h (de X u g) := ⟨part u y ∘ (de X u).symm, by simp⟩
  rw [e, comp_de_mem_universalCocycles_iff]
  refine (AtPoint.base a.point (univ_rep X)).mem_locZ1.trans (and_congr (de X u).toHomeomorph.comp_continuous_iff'.symm ?_)
  simp only [(de X u).surjective.forall, toK_decompositionElement, map_mul, Function.comp_apply, ← a.eq]; rfl
end IsAt

theorem lc_C {y} : y ∈ LocalCohomologyAboveP X (evC X χ) ↔ ∀ b, (y ⟨b, ·⟩) ∈ S.Z₀ b χ := by
  rw [(atC X χ).lc, Prod.forall]
  refine forall_congr' fun u => show (_ ∧ _) ∧ _ ↔ ∀ _, _ ∧ _ ∧ _ from ?_
  simp only [continuous_pi_iff, funext_iff, Function.comp_apply, tw_dec, Pi.add_apply, mulVec_diagonal, forall_and]
  exact ⟨fun h => ⟨h.1.1, h.2, fun j a b => h.1.2 a b j⟩, fun h => ⟨⟨h.1, fun a b j => h.2.2 j a b⟩, h.2.1⟩⟩

theorem lc_red {y} (h : y ∈ LocalCohomologyAboveP X (evA X χ)) : red C y ∈ LocalCohomologyAboveP X (evC X χ) := (atC X χ).lc.2 fun u => by
  obtain ⟨⟨c, m⟩, z⟩ := (atA X χ).lc.1 h u
  refine ⟨⟨continuous_pi fun j => (S.continuous_linear (𝐫).toLinearMap).comp (continuous_pi_iff.1 c j), fun a b => funext fun j =>
    (congrArg 𝐫 (congrFun (m a b) j)).trans ?_⟩, (congrArg (red C) z).trans (map_zero _)⟩
  simp only [Function.comp_apply, ← univ_A, ← univ_C, Pi.add_apply, map_add, mulVec, dotProduct, map_sum, map_mul]; rfl

abbrev v₀ (x : S.Pos A) : S.Slot → Ω S → C := flat ∘ S.vec₀ x

theorem red_vec (k) : red C (flat (S.vec x k)) = v₀ x k := funext fun ω =>
  congrFun (Pi.apply_single (fun b : S.β => red (Γ := S.H b.1) (A := A) C) (fun _ => map_zero _) k.1 (x k) ω.1) ω.2

theorem vec_mem {Z : ∀ b : S.β, Submodule A (S.H b.1 → A)} (h : ∀ k, x k ∈ Z k.1) (k b) : S.vec x k b ∈ Z b := by
  obtain rfl | e := eq_or_ne b k.1 <;> simp [Site.vec, *]

theorem v₀_mem (h : ∀ k, x k ∈ S.Z k.1 χ) (k) : v₀ x k ∈ LocalCohomologyAboveP X (evC X χ) := red_vec (x := x) k ▸ lc_C.2 fun b => Site.red_mem (vec_mem (Z := (S.Z · χ)) h k b)

theorem v₀_off {k : S.Slot} {ω : Ω S} (h : ω.1 ≠ k.1) : v₀ x k ω = 0 := by simp [Site.vec₀, Site.vec, h]
theorem v₀_on (b k g) : v₀ x ⟨b, k⟩ ⟨b, g⟩ = 𝐫 (x ⟨b, k⟩ g) := by simp [Site.vec₀, Site.vec]

theorem exists_pl_ne_zero (h : LinearIndependent C (S.vec₀ x)) : ∃ I, pl (v₀ x) I ≠ 0 := indep_iff.1 (h.map' _ flat.ker)

def bas (h : χ ∈ S.gen) (b) : S.Basis b χ := (Site.exists_basis h.1 (h.2 b.1).ne).some

theorem at_self {q : S.X → Prop} (h : ∀ P : BallNeighbourhood χ, ∀ᶠ χ in P.ballZariskiNhds, q χ) : q χ := BallNeighbourhood.self (h Classical.ofNonempty)

variable (h : χ ∈ S.gen)
include h

def pts (i : Σ b : S.β, Fin (2 * S.a b.1)) : Ω S := ⟨i.1, (bas h i.1).g i.2⟩
def lift (b : S.β) := Fintype.linearCombination A ((bas h b).κ · χ)

theorem lift_mem (b c) : lift h b c ∈ S.Z b χ := by
  rw [lift, Fintype.linearCombination_apply]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (by have := at_self fun P => ((bas h b).sec P k).2; exact this)
@[simp] theorem lift_g (b c j) : lift h b c ((bas h b).g j) = c j := by simp [lift, Fintype.linearCombination_apply, at_self (bas h b).dual]

theorem coords_pts : Coords X χ (pts h) := ⟨fun y m z => funext fun ⟨b, g⟩ => (congrFun (at_self (bas h b).span₀ _ (lc_C.1 m b)) g).trans
    (by simp [show ∀ k, y ⟨b, (bas h b).g k⟩ = 0 from fun k => congrFun z ⟨b, k⟩]),
  fun c => ⟨flat fun b => red C (lift h b fun j => algebraMap C A (c ⟨b, j⟩)), lc_C.2 fun b => Site.red_mem (lift_mem h b fun j => algebraMap C A (c ⟨b, j⟩)), by ext; simp [pts]⟩⟩

theorem exists_pos : ∃ (x : S.Pos A) (I : _), (∀ k, x k ∈ S.Z k.1 χ) ∧ pl (v₀ x) I = 1 := by
  refine ⟨fun k => lift h k.1 (Pi.single (k.2.castLE (by omega)) 1), fun k => pts h ⟨k.1, k.2.castLE (by omega)⟩, fun _ => lift_mem h _ _,
    .trans (congrArg det (Matrix.ext fun ⟨b, i⟩ ⟨c, j⟩ => ?_)) det_one⟩
  obtain rfl | e := eq_or_ne b c
  · simp [pts, Site.vec₀, Site.vec, Pi.single_apply, one_apply]
  · simp [pts, Site.vec₀, Site.vec, e]

theorem exists_two {I} (ne : pl (v₀ x) I ≠ 0) (i : S.Slot) : ∃ v ∈ S.Z i.1 χ, ∃ J,
    pl (v₀ x) I * pl (v₀ (update x i v)) J - pl (v₀ x) J * pl (v₀ (update x i v)) I ≠ 0 := by
  by_contra! H
  have up : ∀ v, v₀ (update x i v) = update (v₀ x) i (flat (Pi.single i.1 (red C v))) := fun v =>
    funext (apply_update (fun (k : S.Slot) (v : S.H k.1.1 → A) => flat (Pi.single k.1 (red C v))) x i v)
  have key : ∀ v ∈ S.Z i.1 χ, plA (v₀ (update x i v)) I ≠ 0 → v₀ (update x i v) i ∈ Submodule.span C (.range (v₀ x)) := fun v m z =>
    mem_span_of_pl_eq_smul (u := pl (v₀ (update x i v)) I / pl (v₀ x) I) (I := I) (funext fun J => by
      rw [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination H v m J) (by simpa using z) i
  simp only [up, update_self] at key
  have all : ∀ v ∈ S.Z i.1 χ, flat (Pi.single i.1 (red C v)) ∈ Submodule.span C (.range (v₀ x)) := fun v m => by_contra fun n => by
    have z := not_not.1 (mt (key v m) n)
    have e : pl (update (v₀ x) i (flat (Pi.single i.1 (red C v)) + v₀ x i)) = pl (v₀ x) := by
      rw [← plA_apply, plA.map_update_add, update_eq_self, plA_apply, plA_apply, add_eq_right]
      rw [plA_apply] at z; exact funext fun J => by simpa [up, z, ne] using H v m J
    have := mem_span_of_pl_eq_smul (e.trans (one_smul C _).symm) (I := I) (e ▸ ne.isUnit) i
    rw [update_self, Submodule.add_mem_iff_left _ (Submodule.subset_span (Set.mem_range_self i))] at this; exact n this
  let F := LinearMap.funLeft C C fun j => pts h ⟨i.1, j⟩
  have le : Submodule.span C (.range (v₀ x)) ≤ (Submodule.span C (.range fun k => F (v₀ x ⟨i.1, k⟩))).comap F := Submodule.span_le.2 (by
    rintro _ ⟨⟨b, k⟩, rfl⟩
    obtain rfl | e := eq_or_ne i.1 b
    · exact Submodule.subset_span ⟨k, rfl⟩
    · exact Submodule.mem_comap.2 ((funext fun j => v₀_off (by exact e) : F (v₀ x ⟨b, k⟩) = 0) ▸ zero_mem _))
  have := finrank_le_of_span_eq_top (R := C) (v := fun k => F (v₀ x ⟨i.1, k⟩)) (Submodule.eq_top_iff'.2 fun c => by
    convert Submodule.mem_comap.1 (le (all _ (lift_mem h _ (algebraMap C A ∘ c)))); ext; simp [F, pts])
  have a := S.two_le i.1.1
  simp at this; omega

theorem ratio {R : Type} [CommRing R] [IsLocalRing R] [Algebra A R] (π : R →+* C) (un : ∀ a, IsUnit a ↔ π a ≠ 0)
    (f g : MultilinearMap A (fun k : S.Slot => S.H k.1.1 → A) ((S.Slot → Ω S) → R))
    (res : ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → ∀ I, π (g x I) = pl (v₀ x) I)
    (prop : ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → ∀ I, pl (v₀ x) I ≠ 0 → ∃ c : R, f x = c • g x) :
    ∃ c : R, ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → f x = c • g x := by
  obtain ⟨x, I, m, one⟩ := exists_pos h
  replace res : ∀ x I, π (g.compLinearMap (fun k => (S.Z k.1 χ).subtype) x I) = pl (v₀ fun k => (x k).1) I := fun x => res _ fun k => (x k).2
  obtain ⟨c, e⟩ := const_ratio (f.compLinearMap fun k => (S.Z k.1 χ).subtype) (g.compLinearMap fun k => (S.Z k.1 χ).subtype)
    (fun x I u => prop _ (fun k => (x k).2) I (by rwa [un, res] at u)) (fun x I u i => by
      rw [un, res] at u
      obtain ⟨v, m, J, z⟩ := exists_two h u i
      exact ⟨⟨v, m⟩, J, by simpa only [un, map_sub, map_mul, res, apply_update fun (k : S.Slot) (v : S.Z k.1 χ) => v.1]⟩)
    (x := fun k => ⟨x k, m k⟩) (I := I) (by rw [un, res]; exact ne_zero_of_eq_one one)
  exact ⟨c, fun x m => congr($e fun k => ⟨x k, m k⟩)⟩

omit h
variable {F : S.Frames} (D : X.Kur F.blocks) (T : Test X Q e)

def plM (m : S.V A →ₗ[A] Ω S → A) := plA.toMultilinearMap.compLinearMap fun k : S.Slot => m ∘ₗ LinearMap.single A (fun b : S.β => S.H b.1 → A) k.1
theorem plM_apply (m) : plM m x = pl (m ∘ S.vec x) := plA_apply (y := m ∘ S.vec x)

def Test.Δ {R : Type} [CommRing R] (ψ : Λ' X →+* R) := ((of T.δ).map ψ).mulVecLin ∘ₗ LinearMap.funLeft R R fun I : S.Slot → ι => e ∘ I
theorem Test.multivectorForm_plucker {R : Type} [CommRing R] (ψ : Λ' X →+* R) (y) : T.Δ ψ (pl y) = form T.δ ψ (y · ∘ e) := rfl

theorem Test.form_ne (f0 : evC X χ T.f ≠ 0) (m : ∀ k, x k ∈ S.Z k.1 χ) (ind : LinearIndependent C (S.vec₀ x)) :
    ∃ J, form T.δ (evC X χ) (v₀ x · ∘ e) J ≠ 0 := ne_iff.1 fun z : _ = (0 : Finset n → C) =>
  smul_ne_zero f0 (ne_iff.2 (exists_pl_ne_zero ind)) (by rw [← T.inv _ _ (v₀_mem m), z, mulVec_zero])

theorem Test.acyclic (f0 : evC X χ T.f ≠ 0) (m : ∀ k, x k ∈ S.Z k.1 χ) (ind : LinearIndependent C (S.vec₀ x)) : ∃ J, X.Acyclic χ Q (S.vec₀ x) J :=
  (T.form_ne f0 m ind).imp fun J ne h s z => by
    obtain ⟨t, rfl⟩ := (T.spec _ f0.isUnit _ (v₀_mem m)).2 J h ne.isUnit ((atC X χ).sel.1 s) (by rw [co, rws, evC_comp]; exact funext z)
    exact ⟨t, fun g => by rw [← univ_C]; rfl⟩

def Test.Z (χ : S.X) := (T.Ψ.map (evA X χ)).mulVecLin.compMultilinearMap (D.D Q χ)

theorem Test.Z_apply (I) : T.Z D χ x I = ∑ J, evA X χ (T.Ψ I J) * D.D Q χ x J := rfl

variable (X χ) in
def IsLift (m : S.V A →ₗ[A] Ω S → A) : Prop := ∀ w : S.V A, m w ∈ LocalCohomologyAboveP X (evA X χ) ∧ ((∀ b, w b ∈ S.Z b χ) → red C (m w) = red C (flat w))

variable (Q χ) in
def IsProportionalOn (m : S.V A →ₗ[A] Ω S → A) : Prop :=
  ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → (∃ J, IsUnit (D.D Q χ x J)) → IsMultipleOfMinors X (evA X χ) Q (m ∘ S.vec x) (D.D Q χ x)

theorem IsLift.pl {m} (l : IsLift X χ m) (hx : ∀ k, x k ∈ S.Z k.1 χ) (I) : 𝐫 (pl (m ∘ S.vec x) I) = pl (v₀ x) I :=
  (map_plucker₂ (𝐫).toRingHom).trans (congrArg (PositionCondition.pl · I) (funext fun k => ((l _).2 (vec_mem (Z := (S.Z · χ)) hx k)).trans (red_vec k)))

variable (f0 : evC X χ T.f ≠ 0)
include h f0

theorem Test.residual : ∃ c : C, c ≠ 0 ∧ ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → (∀ I, 𝐫 (T.Z D χ x I) = c * pl (v₀ x) I) ∧
    ∀ J, evC X χ T.f * 𝐫 (D.D Q χ x J) = c * form T.δ (evC X χ) (v₀ x · ∘ e) J := by
  let _ := (𝐫).toRingHom.toAlgebra
  have one : ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → ∃ u : C, red C (D.D Q χ x) = u • form T.δ (evC X χ) (v₀ x · ∘ e) ∧
      red C (T.Z D χ x) = (u * evC X χ T.f) • pl (v₀ x) := fun x m =>
    ((T.spec _ f0.isUnit _ (v₀_mem m)).1 _ ((atC X χ).tied.1 (D.seed Q T.lines χ h x m))).imp fun u k => ⟨k, by
      rw [mul_smul, ← T.inv _ _ (v₀_mem m), ← mulVec_smul, ← k]; exact funext fun I => (𝐫).toRingHom.map_dotProduct _ _⟩
  let r := (Algebra.linearMap A C).compLeft (S.Slot → Ω S)
  obtain ⟨g, hg⟩ : ∃ g : MultilinearMap A (fun k : S.Slot => S.H k.1.1 → A) _, ∀ x, g x = pl (v₀ x) :=
    ⟨r.compMultilinearMap (plM flat.toLinearMap), fun x => (congrArg r (plM_apply _)).trans
      (funext fun I => (map_plucker₂ (𝐫).toRingHom).trans (congrArg (pl · I) (funext red_vec)))⟩
  obtain ⟨c, hc⟩ := ratio h (.id C) (by simp) (r.compMultilinearMap (T.Z D χ)) g (fun x _ => congrFun (hg x))
    fun x m _ _ => let ⟨u, _, k⟩ := one x m; ⟨_, hg x ▸ k⟩
  simp only [hg] at hc
  have key : ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → ∀ J, evC X χ T.f * 𝐫 (D.D Q χ x J) = c * form T.δ (evC X χ) (v₀ x · ∘ e) J := fun x m J => by
    obtain ⟨u, a, b⟩ := one x m
    have := congrArg (T.Δ (evC X χ) · J) (b.symm.trans (hc x m))
    simp only [_root_.map_smul, T.multivectorForm_plucker, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, ← red_apply, a, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨c, ?_, fun x m => ⟨congrFun (hc x m), key x m⟩⟩
  obtain ⟨x, I, m, one⟩ := exists_pos h
  have ind := LinearIndependent.of_comp flat.toLinearMap (indep_iff.2 ⟨I, ne_zero_of_eq_one one⟩)
  obtain ⟨J, ac⟩ := T.acyclic f0 m ind
  obtain P : BallNeighbourhood χ := Classical.ofNonempty
  obtain ⟨w, sec, rfl⟩ : ∃ w : S.X → S.Pos A, (∀ k : S.Slot, P.Sec (F.blocks.hi k.1) (w · k)) ∧ x = w χ := by
    refine ⟨fun ξ k => ∑ j, x k ((bas h k.1).g j) • (bas h k.1).κ j ξ, fun k => .mono (Z := S.Z k.1) (.sum _ fun j _ => ?_) ?_,
      funext fun k => at_self (bas h k.1).span _ (m k)⟩
    · exact ⟨fun g => (BallNeighbourhood.Reg.const _).mul (((bas h k.1).sec P j).1 g), ((bas h k.1).sec P j).2.mono fun _ => Submodule.smul_mem _ _⟩
    · filter_upwards [Site.eventually_clean h.1 P, (h.2 k.1.1).flat.eventually P] with ξ using F.laws.flat _ ξ
  obtain ⟨G, -, k⟩ := D.hol Q T.lines χ (.inl h) P w sec J
  obtain ⟨a, b⟩ := BallNeighbourhood.self k
  exact left_ne_zero_of_mul (key _ m J ▸ mul_ne_zero f0 ((CrystallineBlocks.isUnit_iff C).1 (a h ▸ b ind ac)))

theorem Test.unit_iff (m : ∀ k, x k ∈ S.Z k.1 χ) : (∃ J, IsUnit (D.D Q χ x J)) ↔ ∃ I, pl (v₀ x) I ≠ 0 := by
  obtain ⟨c, c0, H⟩ := T.residual h D f0
  simp only [CrystallineBlocks.isUnit_iff C, ne_eq, ← not_forall, not_iff_not]
  exact ⟨fun z I => by simpa [T.Z_apply, z, c0] using (H x m).1 I, fun z J => by
    have := (H x m).2 J
    rw [← T.multivectorForm_plucker, show pl (v₀ x) = 0 from funext z] at this; simpa [f0] using this⟩

theorem Test.Z_eq {m} (l : IsLift X χ m) (t : IsProportionalOn χ Q D m) :
    ∃ u : Aˣ, ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → T.Z D χ x = u.1 • pl (m ∘ S.vec x) ∧
      ∀ J, evC X χ T.f * 𝐫 (D.D Q χ x J) = 𝐫 u * form T.δ (evC X χ) (v₀ x · ∘ e) J := by
  have := CrystallineBlocks.isLocalRing C A
  obtain ⟨u, hu⟩ := ratio h (𝐫).toRingHom (fun _ => CrystallineBlocks.isUnit_iff C) (T.Z D χ) (plM m) (fun x k => by rw [plM_apply]; exact l.pl k) fun x k I z => by
    obtain ⟨u, e⟩ := (T.spec (evA X χ) ((CrystallineBlocks.isUnit_iff C).2 f0) (m ∘ S.vec x) fun _ => (l _).1).1 _ (t x k ((T.unit_iff h D f0 k).2 ⟨I, z⟩))
    exact ⟨u * evA X χ T.f, by rw [plM_apply, mul_smul, ← T.inv _ (m ∘ S.vec x) fun _ => (l _).1, ← mulVec_smul, ← e]; rfl⟩
  simp only [plM_apply] at hu
  obtain ⟨c, c0, H⟩ := T.residual h D f0
  obtain ⟨x, I, k, one⟩ := exists_pos h
  obtain rfl : 𝐫 u = c := by simpa [hu x k, l.pl k, one] using (H x k).1 I
  exact ⟨((CrystallineBlocks.isUnit_iff C).2 c0).unit, fun x k => ⟨hu x k, (H x k).2⟩⟩

end ArtinSoluble.L.Crys.PositionCondition
