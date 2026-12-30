import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.ClassicalPoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LaurentCoefficients
noncomputable section
namespace ArtinSoluble.L.Fam.AtAux
open IsLocalRing Filter Topology Ultra Iwasawa
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {G H A A₁ A₂ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [CommRing A₂] [IsLocalRing A₂] [IsNoetherianRing A₂] [PComplete p A₂]
  (E : Edge p G) (C : Type) [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [NormedAlgebra C (Ultra ℂ_[p])]

open Edge Chars ArtinSoluble.L.Pow in
theorem tendsto_θ (z : ℕ → Roots p C) : Tendsto (fun n => E.θ (z n) n) atTop (E.near C) := by
  suffices h : Tendsto (fun n => ‖E.t (E.θ (z n) n)‖) atTop (𝓝 1) from E.tendsto_near.2 fun c =>
    ((h.pow c).eventually_const_le ((inv_p_lt p).trans_eq (one_pow c).symm)).mono fun n k =>
      ⟨k, fun d _ e => by simp [E.θ_eq_one (z n) n e]⟩
  refine tendsto_order.2 ⟨fun r hr => ?_, fun _ h => .of_forall fun _ => (E.norm_t_lt _).trans h⟩
  obtain ⟨ε, h0, h1⟩ := exists_between (inv_p_pos p)
  obtain ⟨k, hk⟩ := (eventually_pow p C hr h0).exists
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).norm.eventually_lt_const
    (u := ‖(p ^ k : ℕ) * (E.ℓ E.γ).toAdd‖) (by rw [norm_zero, norm_pos_iff]; simp [hp.out.ne_zero, E.ℓ_γ])] with n hn
  by_contra! h
  obtain ⟨j, hj⟩ := (z n).exists_pow_eq_one ((E.ℓ E.γ).toAdd / (p : ℚ_[p]) ^ n)
  have := eq_one_of_pow p (pow_ne_zero j hp.out.ne_zero) ((hk _ h).trans_lt h1) (by rw [pow_right_comm, θ_apply, hj, one_pow])
  rw [θ_apply, (z n).pow_eq_one_iff, ← mul_div_assoc, norm_div, div_le_one (norm_pos_iff.2 (by simp [hp.out.ne_zero]))] at this
  exact hn.not_ge this

theorem spec_spec (f : A →+* A₁) [IsLocalHom f] (g : A₁ →+* A₂) [IsLocalHom g] (x) : E.spec g (E.spec f x) = E.spec (g.comp f) x := Edge.map_map _ _ _ _ E.isHom_id x
theorem spec_congr {f g : A →+* A₁} [IsLocalHom f] [IsLocalHom g] (e : f = g) (x) : E.spec f x = E.spec g x := by subst e; rfl
theorem spec_map {E' : Edge p H} {φ} (k : E.IsHom E' φ) (f : A →+* A₁) [IsLocalHom f] (g : A₁ →+* A₂) [IsLocalHom g] (x) :
    E'.spec g (Edge.map k f x) = Edge.map k (.id _) (E.spec (g.comp f) x) :=
  (Edge.map_map (h := k) (f := f) E'.isHom_id g k x).trans (Edge.map_map (h := E.isHom_id) (f := g.comp f) k (.id _) k x).symm
theorem val_spec {ι : A₁ →+* Ultra ℂ_[p]} (h : IsPoint ι) (f : A →+* A₁) [IsLocalHom f] {x : E.𝔸 A} (o : x.IsOver) :
    E.val ι (E.spec f x) =ᶠ[E.near C] E.val (ι.comp f) x := Edge.val_map (E := E) (C := C) h E.isHom_id f o
theorem sub_incl {C C' : Coef p} (h : C ≤ C') : C'.WW.subtype.comp (Coef.inclusionUltralimitRing h) = C.WW.subtype := RingHom.ext (Coef.coe_inclusionUltralimitRing h)
theorem same {y y' : Pt p A} (e : y.x = y'.x) (x) :
    E.spec (Coef.inclusionUltralimitRing (le_sup_left (b := y'.C))) (E.spec y.f x) = E.spec (Coef.inclusionUltralimitRing (le_sup_right (a := y.C))) (E.spec y'.f x) := by
  rw [spec_spec, spec_spec]; exact spec_congr E (RingHom.ext fun a => Subtype.ext (by simpa [Pt.x] using DFunLike.congr_fun e a)) x
theorem exists_inv {x} {Θ : E.𝔸 A} (h : OverAt E x Θ) (u : IsUnit Θ) : ∃ v, Θ * v = 1 ∧ OverAt E x v :=
  u.exists_right_inv.imp fun _ e => ⟨e, h.imp fun _ k => ⟨k.1, k.2.of_mul_eq_one (by rw [← RingHom.map_mul, e, RingHom.map_one])⟩⟩
theorem ext_spec (f : A →+* A₁) [IsLocalHom f] : Bdry.Extends (E.spec f) (mapCoeff G f) := ⟨by simp, fun a ha => by simpa using E.isHom_id.I_le f ha⟩

theorem spec_twist [IsAdicComplete (maximalIdeal A) A] [IsAdicComplete (maximalIdeal A₁) A₁] (f : A →+* A₁) [IsLocalHom f] (η : G →* Aˣ) (h x) :
    ∃ k, E.spec f (E.twist η h x) = E.twist ((Units.map f.toMonoidHom).comp η) k (E.spec f x) := by
  have k : ∀ g, f (η g) - 1 ∈ maximalIdeal A₁ := fun g => by simpa only [map_sub, map_one] using map_nonunit f _ (h g)
  refine ⟨k, (DFunLike.congr_fun (Bdry.hom_ext (E.𝕀 A₁) (F := (E.twist ((Units.map f.toMonoidHom).comp η) k).comp (E.spec f)) (F' := (E.spec f).comp (E.twist η h))
    (fun a m => (Submodule.sub_mem_iff_left _ ((ext_spec E f).mem (Ideal.mem_map_of_mem _ m))).1 (E.twist_sub_mem _ _ _)) fun a => ?_) x).symm⟩
  simp only [RingHom.comp_apply, (ext_spec E f).eq, E.twist_algebraMap]
  have : ∀ (t : Iwasawa A G ≃ₐ[A] Iwasawa A G) (u : Iwasawa A₁ G ≃ₐ[A₁] Iwasawa A₁ G), (∀ g, t (of A g) = algebraMap A _ (η g) * of A g) →
      (∀ g, u (of A₁ g) = algebraMap A₁ _ (f (η g)) * of A₁ g) → u (mapCoeff G f a) = mapCoeff G f (t a) := fun t u x y =>
    DFunLike.congr_fun (ringHom_ext' (F := u.toRingHom.comp (mapCoeff G f)) (F' := (mapCoeff G f).comp t.toRingHom)
      (maximalIdeal _) (PComplete.mem_maximalIdeal p _) (fun g => by simpa [y, Iwasawa.isUnit_iff] using k g) (by simp) (by simp [x, y])) a
  refine (E.twist_algebraMap _ _ _).trans (congrArg _ ?_)
  apply this <;> intro g <;> exact twist_of _ _ _ _ g

theorem descent' [IsDomain A] [IsDomain A₁] [IsPrincipalIdealRing A] (f : A →+* A₁) [IsLocalHom f] (inj : Function.Injective f)
    {ι : Type} [Fintype ι] (s : ι → A₁) (gen : ∀ x, ∃ w : ι → A, ∑ i, f (w i) * s i = x) :
    Function.Injective (E.spec f) ∧ ∀ x, (E.spec f x).IsOver → x.IsOver := by
  obtain ⟨⟨r, lin, one⟩, rad⟩ : (∃ r : A₁ →+ A, (∀ a b, r (f a * b) = a * r b) ∧ r 1 = 1) ∧ maximalIdeal A₁ ≤ ((maximalIdeal A).map f).radical := by
    let _ := f.toAlgebra
    have : FaithfulSMul A A₁ := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
    have : Module.Finite A A₁ := .of_surjective (Fintype.linearCombination A s) gen
    have b := Module.finBasis A A₁
    obtain ⟨i, u, e⟩ : ∃ i, IsUnit (b.repr 1 i) := by
      by_contra! n
      exact (show (1 : A₁) ∈ maximalIdeal A₁ from b.sum_repr 1 ▸ sum_mem fun i _ => Ideal.mul_mem_right _ _ (map_nonunit f _ (n i))) isUnit_one
    refine ⟨⟨(u⁻¹.1 • b.coord i).toAddMonoidHom, (u⁻¹.1 • b.coord i).map_smul, by simp [← e]⟩, ?_⟩
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P ⟨l, k⟩ => (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) P
      (isMaximal_iff A |>.2 ((maximalIdeal.isMaximal A).eq_of_le (k.comap f).ne_top (Ideal.map_le_iff_le_comap.1 l)).symm))).ge
  obtain ⟨e, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := E.I A₁) (J := (E.I A).map (mapCoeff G f)) (E.I_le
    (fun a m => (rad m).imp fun n k => map_pow (algebraMap A₁ (Iwasawa A₁ G)) a n ▸
      (Ideal.map_le_iff_le_comap (K := ((E.I A).map (mapCoeff G f)).comap (algebraMap A₁ _))).2 (fun a m => by simpa using Ideal.mem_map_of_mem (mapCoeff G f) (E.algebraMap_mem_I m)) k)
    fun d x y => Ideal.le_radical (by simpa using Ideal.mem_map_of_mem (mapCoeff G f) (E.of_sub_one_mem_I A x y))) (IsNoetherian.noetherian _)
  have mul := mapAdd_mapCoeff_mul (G := G) f r lin
  have sec : ∀ a, mapAdd G r (mapCoeff G f a) = a := fun a => ext_coeff fun U g => by rw [coeff_proj_mapAdd, coeff_proj_mapCoeff, ← mul_one (f _), lin, one, mul_one]
  have mem : ∀ J : Ideal (Iwasawa A G), ∀ b ∈ J.map (mapCoeff G f), ∀ c, mapAdd G r (b * c) ∈ J := fun J b m => by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ a b c => by rw [add_mul, map_add]; exact add_mem (a c) (b c))
      (fun a x _ h c => by rw [smul_eq_mul, mul_comm a, mul_assoc]; exact h _) m
    rintro _ ⟨a, m, rfl⟩ c; rw [mul]; exact J.mul_mem_right _ m
  have X := ext_spec E f
  have hT : mapCoeff G f (E.T A) = E.T A₁ := by simp [Edge.T]
  have sub : ∀ {R : Type} [CommRing R] {I : Ideal R} {T : R} (a b : R) (i j : ℕ), algebraMap R _ a * Bdry.inv I T ^ i - algebraMap R _ b * Bdry.inv I T ^ j =
      algebraMap R _ (T ^ j * a - T ^ i * b) * Bdry.inv I T ^ (i + j) := fun {R _ I T} a b i j => by
    simp only [map_sub, map_mul, map_pow]
    linear_combination algebraMap R _ b * Bdry.inv I T ^ j * pow_mul_pow_eq_one i (Bdry.T_mul_inv I T) - algebraMap R _ a * Bdry.inv I T ^ i * pow_mul_pow_eq_one j (Bdry.T_mul_inv I T)
  have key : ∀ x (b : Iwasawa A₁ G) (j k : ℕ), E.spec f x - algebraMap _ _ b * Bdry.inv _ _ ^ j ∈ E.𝕀 A₁ ^ (e * k) → x - algebraMap _ _ (mapAdd G r b) * Bdry.inv _ _ ^ j ∈ E.𝕀 A ^ k := fun x b j k h => by
    obtain ⟨a, i, m⟩ := Bdry.approx x (max k (e * k))
    have := sub_mem h (X.mem_pow (Ideal.pow_le_pow_right le_sup_right m))
    rw [map_sub, X.term hT, sub_sub_sub_cancel_left, sub, Bdry.term_mem_iff, pow_mul] at this
    have := mem (E.I A ^ k) _ ((Ideal.map_pow _ _ k).ge (Ideal.pow_right_mono le k this)) 1
    rw [mul_one, map_sub, ← hT, ← map_pow, ← map_pow, mul, mul, sec] at this
    rwa [← Submodule.sub_mem_iff_left _ (Ideal.pow_le_pow_right le_sup_left m), sub_sub_sub_cancel_left, sub, Bdry.term_mem_iff]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x z => IsHausdorff.haus' (I := E.𝕀 A) x fun k => by simpa [SModEq.zero, z] using key x 0 0 k,
    fun x ⟨c, m, h⟩ => ⟨c * e, c * e + m, Bdry.over_iff.2 fun k => ?_⟩⟩
  obtain ⟨b, h⟩ := Bdry.over_iff.1 h (e * (k + 1))
  rw [show c * e * k + (c * e + m) = c * (e * (k + 1)) + m by ring]
  exact ⟨_, key x b _ _ (Ideal.pow_le_pow_right (Nat.le_succ _) h)⟩

theorem descent {C C' : Coef p} (h : C ≤ C') : Function.Injective (E.spec (Coef.inclusionUltralimitRing h)) ∧ ∀ x, (E.spec (Coef.inclusionUltralimitRing h) x).IsOver → x.IsOver := by
  obtain ⟨ι, _, s, gen⟩ := C'.exists_gens
  refine descent' E _ (fun a b e => by simpa using congrArg Subtype.val e) (fun i => ⟨_, C'.mem_ultralimitRing.2 ⟨_, fun _ => Coef.Oc_le_Br (s i).2, .const _⟩⟩) fun x => ?_
  obtain ⟨a, m, l⟩ := C'.mem_ultralimitRing.1 x.2
  choose w e using fun n => gen _ (m n)
  choose z k using fun i => exists_hasLim (.of_forall fun n => C.exists_dv_Br.choose_spec.le _ (Coef.Wr_le_unramifiedCompositumRing (w n i).2))
  exact ⟨fun i => ⟨z i, C.mem_ultralimitRing.2 ⟨_, fun n => Coef.Wr_le_unramifiedCompositumRing (w n i).2, k i⟩⟩, Subtype.ext (by
    simpa using ((HasLim.sum .univ fun i _ => (k i).mul (.const (s i).1)).congr (.of_forall e)).unique l)⟩
end ArtinSoluble.L.Fam.AtAux
