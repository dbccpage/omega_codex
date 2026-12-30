import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Rigidity
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Plane

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Restriction

open Matrix Filter Topology IsLocalRing

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G} {T : Type}
  [CommGroup T] [TopologicalSpace T]

section Measures

theorem eq_zero_of_forall_pow_dvd [IsFree p T] {a : Iwasawa p T} (h : ∀ k, (p : Iwasawa p T) ^ k ∣ a) :
    a = 0 := by
  by_contra ha
  obtain ⟨k, hk⟩ := FiniteMultiplicity.of_prime_left (Iwasawa.prime_p p T) ha
  exact hk (h _)

variable (F : TraceFamily ρ T)

theorem dvd_of_forall {a : Iwasawa p T}
    (h : ∀ γ, (p : Iwasawa p _) ∣ Iwasawa.map p F.toPlane (Iwasawa.map p (F.act γ) a)) :
    (p : Iwasawa p T) ∣ a := by
  have := F.isFree
  let q := (Ideal.span {(p : Iwasawa p (PlaneGroup p))}).comap (Iwasawa.map p F.toPlane)
  obtain ⟨I, hmem⟩ : ∃ I : Ideal (Iwasawa p T), ∀ b, b ∈ I ↔ ∀ γ, Iwasawa.map p (F.act γ) b ∈ q :=
    ⟨⨅ γ, q.comap (Iwasawa.map p (F.act γ)), fun _ => by simp only [Ideal.mem_iInf, Ideal.mem_comap]⟩
  have hI : Iwasawa.IsVirtuallyStable F.equiv I := .of_full ρ F.equiv_act fun γ b hb =>
    (hmem _).2 fun δ => by
      rw [← F.map_act_mul]
      exact (hmem b).1 hb (δ * γ)
  by_contra ha
  have hq : q.IsMaximal := hI.isMaximal_of_le
    (fun e => ha (Ideal.mem_span_singleton.1 (e ((hmem a).2 fun γ =>
      Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 (h γ)))))) (by simp [q])
    fun b hb => by simpa only [F.map_act_one] using (hmem b).1 hb 1
  have hx : IsBasis p fun i : Fin 2 => (.ofAdd (Pi.single i 1) : PlaneGroup p) := ⟨.refl _, fun _ => rfl⟩
  obtain ⟨x, e⟩ := F.toPlane_surjective (.ofAdd (Pi.single 0 1))
  have := (Iwasawa.augmentationIdeal_lt_maximalIdeal p T).le (Iwasawa.of_sub_one_mem x)
  rw [← eq_maximalIdeal hq] at this
  exact hx.notMem_span_insert_image hx.span_of_sub_one (Set.notMem_empty 0)
    (by simpa [q, Iwasawa.map_of, e] using this)

theorem pow_dvd_of_forall {a : Iwasawa p T} {k : ℕ}
    (h : ∀ γ, (p : Iwasawa p _) ^ k ∣ Iwasawa.map p F.toPlane (Iwasawa.map p (F.act γ) a)) :
    (p : Iwasawa p T) ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨b, rfl⟩ := dvd_of_forall F fun γ => (dvd_pow_self _ k.succ_ne_zero).trans (h γ)
    simp only [pow_succ', map_mul, map_natCast] at h ⊢
    exact mul_dvd_mul_left _ (ih fun γ => (mul_dvd_mul_iff_left (Iwasawa.prime_p p _).ne_zero).1 (h γ))

theorem eq_of_forall {a b : Iwasawa p T} (h : ∀ γ, Iwasawa.map p F.toPlane (Iwasawa.map p (F.act γ) a) =
    Iwasawa.map p F.toPlane (Iwasawa.map p (F.act γ) b)) : a = b :=
  have := F.isFree
  sub_eq_zero.1 <| eq_zero_of_forall_pow_dvd fun _ => pow_dvd_of_forall F fun γ => by simp [h γ]

theorem tendsto_pow [IsFree p T] {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (Iwasawa p T)}
    (h : M.map (Iwasawa.augmentation p T) = 1) : Tendsto (fun k => M ^ p ^ k) atTop (𝓝 1) := by
  have key (k : ℕ) : ∀ i j, (M ^ p ^ k - 1) i j ∈ maximalIdeal (Iwasawa p T) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (Iwasawa.augmentation p T).mapMatrix (∑ a ∈ .range p, (M ^ p ^ k) ^ a) = p • 1 := by
        simp only [map_sum, map_pow]
        simp [h]
      intro i j
      rw [pow_succ p, pow_mul, ← mul_geom_sum, Matrix.mul_apply, pow_succ]
      refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (ih i l) (Iwasawa.mem_maximalIdeal_iff_dvd.2 ?_)
      exact ⟨_, (congr_fun₂ e l j).trans (nsmul_eq_mul p ((1 : Matrix ι ι ℤ_[p]) l j))⟩
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_sub_nhds_zero_iff.1 ?_
  exact (Iwasawa.hasBasis_nhds_zero_maximalIdeal_pow p T).tendsto_right_iff.2 fun m _ =>
    eventually_atTop.2 ⟨m, fun k hk => Ideal.pow_le_pow_right hk (key k i j)⟩

end Measures

variable {F : TraceFamily ρ T} (P : F.PlaneRepresentation)

def kernelRep : kernel ρ →* Matrix (Index n) (Index n) (Iwasawa p (PlaneGroup p)) :=
  P.rep.comp (Subgroup.inclusion P.kernel_le)

theorem trace_kernelRep (ν : kernel ρ) : (kernelRep P ν).trace = Iwasawa.map p F.toPlane (F.trace ν) :=
  P.trace_rep _

theorem span_augmentation :
    Submodule.span ℤ_[p] (Set.range fun γ => (P.rep γ).map (Iwasawa.augmentation p _)) = ⊤ :=
  span_eq_top_of_symplectic ((Iwasawa.augmentation p _).toRingHom.mapMatrix.toMonoidHom.comp P.rep)
    fun A hA =>
      have ⟨γ, hγ⟩ := ρ.full _ (block_mem det_one hA)
      ⟨⟨γ, (P.mem_domain _).2 ⟨A, hA, hγ⟩⟩, P.map_augmentation hγ⟩

theorem exists_intertwiner {γ : G} {B : Matrix (Fin 2) (Fin 2) ℤ_[p]} {A : Matrix (Index n) (Index n) ℤ_[p]}
    (hA : A ∈ symplecticGroup (Fin n) ℤ_[p]) (hγ : ρ.hom γ = block B A) :
    ∃ u : Matrix (Index n) (Index n) (Iwasawa p (PlaneGroup p)), u.map (Iwasawa.augmentation p _) = A ∧
      ∀ ν, kernelRep P (MulAut.conjNormal γ ν) * u =
        u * (kernelRep P ν).map (Iwasawa.map p (planeMap B)) := by
  lift A to symplecticGroup (Fin n) ℤ_[p] using hA
  let ε : Iwasawa p (PlaneGroup p) →+* ℤ_[p] := Iwasawa.augmentation p (PlaneGroup p)
  have : IsLocalHom ε := .of_surjective _ Iwasawa.augmentation_surjective
  let ι := (algebraMap ℤ_[p] (Iwasawa p (PlaneGroup p))).mapMatrix.toMonoidHom.comp
    (symplecticGroup (Fin n) ℤ_[p]).subtype
  have hι (C) : (ι C).map ε = C := Matrix.ext fun _ _ => (Iwasawa.augmentation p _).commutes _
  have hinv : ι A * ι A⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hconj (h : P.domain) : ∃ C : symplecticGroup (Fin n) ℤ_[p], ρ.hom h = block 1 C.1 ∧
      ρ.hom (γ * h * γ⁻¹) = block 1 (A * C * A⁻¹).1 := by
    obtain ⟨C, hC, e⟩ := (P.mem_domain _).1 h.2
    refine ⟨⟨C, hC⟩, e, ((Group.isUnit γ).map ρ.hom).mul_right_cancel ?_⟩
    rw [← map_mul, inv_mul_cancel_right, map_mul, hγ, e, block_mul, block_mul, ← Submonoid.coe_mul,
      inv_mul_cancel_right, mul_one, one_mul]
    rfl
  choose C hC hC' using hconj
  let c : P.domain →* P.domain := ((MulAut.conj γ).toMonoidHom.comp P.domain.subtype).codRestrict _
    fun h => (P.mem_domain _).2 ⟨_, Subtype.prop _, hC' h⟩
  let r := (Iwasawa.map p (planeMap B)).toRingHom.mapMatrix.toMonoidHom.comp P.rep
  have hr (h) : (r h).map ε = (P.rep h).map (Iwasawa.augmentation p _) :=
    Matrix.ext fun _ _ => Iwasawa.augmentation_map _ _
  let r' : P.domain →* Matrix (Index n) (Index n) (Iwasawa p (PlaneGroup p)) :=
    { toFun h := ι A⁻¹ * P.rep (c h) * ι A
      map_one' := by rw [map_one, map_one, mul_one, mul_eq_one_comm, hinv]
      map_mul' _ _ := by simp only [map_mul, mul_assoc, ← mul_assoc (ι A) (ι A⁻¹), hinv, one_mul] }
  have hr' (h) : r' h = ι A⁻¹ * P.rep (c h) * ι A := rfl
  obtain ⟨u, hu, e⟩ := exists_conj_of_map_eq ε Iwasawa.augmentation_surjective r r'
    (by simpa only [hr] using span_augmentation P)
    (fun h => by
      rw [hr', trace_mul_cycle, hinv, one_mul, P.trace_rep]
      refine (F.map_trace_conj (F.toPlane_act_of_block_one (hC' h))).trans
        (.trans ?_ (AddMonoidHom.map_trace (Iwasawa.map p (planeMap B)) (P.rep h)))
      rw [P.trace_rep, Iwasawa.map_map, Iwasawa.map_map]
      congr 2
      exact DFunLike.ext _ _ (F.toPlane_act hγ))
    fun h => by
      rw [hr, hr', Matrix.map_mul, Matrix.map_mul, hι, hι, P.map_augmentation (hC h),
        show (P.rep (c h)).map ε = _ from P.map_augmentation (hC' h)]
      exact congrArg Subtype.val (by group : A⁻¹ * (A * C h * A⁻¹) * A = C h)
  refine ⟨ι A * u, (Matrix.map_mul (f := ε)).trans (by rw [hι, hu, mul_one]), fun ν => ?_⟩
  have := congrArg (ι A * ·) (e ⟨ν, P.kernel_le ν.2⟩)
  simp only [hr', ← mul_assoc, hinv, one_mul] at this ⊢
  exact this

theorem exists_involution : ∃ (γ : G) (ν : kernel ρ), ρ.hom γ = block (-1) 1 ∧ γ * γ = ν ∧
    ∀ δ : G, kernelRep P (MulAut.conjNormal δ ν) = 1 := by
  obtain ⟨γ₀, h₀⟩ := ρ.full (block (-1) 1) (block_mem (by simp [det_neg]) (one_mem _))
  have hsq {γ : G} (h : ρ.hom γ = block (-1) 1) : ρ.hom (γ * γ) = 1 := by
    rw [map_mul, h, block_mul, neg_mul_neg, mul_one, mul_one, block_one]
  have hpow (k : ℕ) : ρ.hom (γ₀ ^ p ^ k) = block (-1) 1 := by
    obtain ⟨m, hm⟩ : Odd (p ^ k) := (Nat.Prime.odd_of_ne_two Fact.out (by have := F.prime; omega)).pow
    rw [hm, pow_succ, pow_mul, map_mul, map_pow, sq, hsq h₀, one_pow, one_mul, h₀]
  obtain ⟨γ, hγ⟩ : ∃ γ, Tendsto (fun k : ℕ => γ₀ ^ p ^ k) (Ultrafilter.of atTop).toFilter (𝓝 γ) :=
    ⟨_, ((Ultrafilter.of atTop).map fun k => γ₀ ^ p ^ k).le_nhds_lim⟩
  have h : ρ.hom γ = block (-1) 1 :=
    (isClosed_eq (map_continuous ρ.hom) continuous_const).mem_of_tendsto hγ (.of_forall hpow)
  refine ⟨γ, ⟨_, hsq h⟩, h, rfl, fun δ => ?_⟩
  let ν : kernel ρ := MulAut.conjNormal δ ⟨_, hsq h₀⟩
  refine tendsto_nhds_unique ?_ ((tendsto_pow (P.map_augmentation (γ := ⟨ν, P.kernel_le ν.2⟩)
    ((hom_kernel ν).trans block_one.symm))).mono_left (Ultrafilter.of_le _))
  simp only [← map_pow]
  refine (P.continuous.tendsto _).comp (tendsto_subtype_rng.2 ?_)
  refine (((hγ.mul hγ).const_mul δ).mul_const δ⁻¹).congr fun k => ?_
  rw [← (Commute.refl γ₀).mul_pow, ← conj_pow]
  rfl

theorem exists_not_commute (hF : F.IsIrreducible) : ∃ ν ν', ¬Commute (kernelRep P ν) (kernelRep P ν') := by
  by_contra! h
  obtain ⟨x, hx⟩ := exists_ne (1 : PlaneGroup p)
  obtain ⟨χ, hχ, h1⟩ := Iwasawa.exists_generic_character p {x} (by simpa using hx.symm)
  obtain ⟨x, rfl⟩ := F.toPlane_surjective x
  let r := (Iwasawa.eval p χ hχ).toRingHom.mapMatrix.toMonoidHom.comp (kernelRep P)
  have hr := hF _ (Iwasawa.isOpen_ker_comp hχ F.toPlane)
    (fun e => h1 _ (Finset.mem_singleton_self _) (DFunLike.congr_fun e x)) r fun ν => by
      rw [← Iwasawa.eval_map χ hχ, ← trace_kernelRep P, AddMonoidHom.map_trace]
      rfl
  let i : Fin n := ⟨0, F.genus⟩
  have : entryLinearMap (PadicAlgCl p) (PadicAlgCl p) (.inl i : Index n) (.inr i : Index n) = 0 :=
    LinearMap.ext_on_range hr fun ν => by
      obtain ⟨c, hc⟩ := Burnside.exists_eq_smul_one hr (a := r ν)
        (Set.forall_mem_range.2 fun ν' => (h ν' ν).map (Iwasawa.eval p χ hχ).toRingHom.mapMatrix)
      simp [hc]
  exact one_ne_zero (LinearMap.congr_fun this (.of fun _ _ => 1))

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Restriction
