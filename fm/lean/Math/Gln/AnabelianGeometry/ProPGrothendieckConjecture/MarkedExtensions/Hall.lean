import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Extension

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open Pointwise MulAction
theorem hall_exists_pow_prime_pow_eq_one_of_isPGroup {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q) (α : MulAut Q)
    (h : ∀ (l : Q →* Multiplicative (ZMod p)) x, l (α x) = l x) : ∃ a, α ^ p ^ a = 1 := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos α).ne' (fun {r} hr d => ?_) ▸ pow_orderOf_eq_one α⟩
  by_contra c
  have : Fact r.Prime := ⟨hr⟩
  let γ := α ^ (orderOf α / r)
  have o : orderOf γ = r := orderOf_pow_orderOf_div (orderOf_pos α).ne' d
  have k : ∀ (l : Q →* Multiplicative (ZMod p)) (m : ℕ) x, l ((α ^ m) x) = l x := fun l m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun x => by rw [pow_succ, MulAut.mul_apply, ih, h]
  let Φ : Subgroup Q := ⨅ l : Q →* Multiplicative (ZMod p), l.ker
  have := subgroup_eq_top_of_characters_zmod_trivial hQ (γ.toMonoidHom.eqLocus (.id _)) fun l hl => MonoidHom.ext fun x => by
    let Y : SubMulAction (Subgroup.zpowers γ) Q := ⟨{y | ∀ l : Q →* Multiplicative (ZMod p), l y = l x}, fun u y hy l => by
      obtain ⟨m, e⟩ := (mem_powers_iff_mem_zpowers (x := γ)).2 u.2
      rw [← hy l, Subgroup.smul_def, ← e]
      exact (pow_mul α _ m ▸ k l _ y :)⟩
    obtain ⟨b, hb⟩ := (hQ.to_subgroup Φ).exists_card_eq
    have e : Y ≃ Φ := (Equiv.mulLeft x⁻¹).subtypeEquiv fun y => by
      simp only [Φ, Subgroup.mem_iInf, MonoidHom.mem_ker, Equiv.coe_mulLeft, map_mul, map_inv, inv_mul_eq_one]
      exact forall_congr' fun _ => eq_comm
    obtain ⟨y, hy⟩ := (IsPGroup.of_card (p := r) (n := 1) (G := Subgroup.zpowers γ) (by simp [o])).nonempty_fixed_point_of_prime_not_dvd_card Y (by
      rw [Nat.card_congr e, hb]; exact fun d => c ((Nat.prime_dvd_prime_iff_eq hr hp.out).1 (hr.dvd_of_dvd_pow d)))
    exact (y.2 l).symm.trans (hl _ (congrArg Subtype.val (hy ⟨γ, Subgroup.mem_zpowers _⟩)))
  rw [show γ = 1 from MulEquiv.ext fun x => this.ge (Subgroup.mem_top x), orderOf_one] at o
  exact hr.ne_one o.symm
theorem hallSubgroup_holds : SurfaceGroupAffineActions := by
  intro p hp g n F _ _ _ S G _ _ j h
  classical
  choose l σ c e using h
  have l1 : ∀ x, l x = x • 1 := fun x => by simp [e]
  have sm : ∀ x y q, σ (x * y) q = σ x (σ y q) := fun x y q => by
    have := e (x * y) q
    rw [mul_smul, l1, mul_smul, ← l1 y, e, e, e, map_mul, mul_assoc] at this
    simpa using this.symm
  let s : G →* MulAut F := MonoidHom.mk' σ fun x y => MulEquiv.ext (sm x y)
  have fin : ∀ (D : Type) [Group D] [Finite D], Finite {t : F →* D // IsLocallyConstant t} := fun D _ _ => Finite.of_injective _ (locallyConstant_hom_generator_values_injective D S.dense)
  let A (D : Type) [Group D] : MulAction G {t : F →* D // IsLocallyConstant t} :=
    { smul x t := ⟨t.1.comp (s x⁻¹).toMonoidHom, t.2.comp_continuous (c _)⟩
      one_smul t := Subtype.ext (MonoidHom.ext fun q => show t.1 (s 1⁻¹ q) = _ by simp)
      mul_smul x y t := Subtype.ext (MonoidHom.ext fun q => show t.1 (s _ q) = t.1 (s _ (s _ q)) by simp) }
  let _ := A (Multiplicative (ZMod p))
  have := fin (Multiplicative (ZMod p))
  refine ⟨(toPermHom G {t : F →* Multiplicative (ZMod p) // IsLocallyConstant t}).ker, Subgroup.FiniteIndex.index_ne_zero, fun C hC => ?_⟩
  have lc := (gr_lc (fun z : (Fin j → F) × (Fin j → F) => z.1 * z.2 ∈ C) ((LocallyConstant.ofIsClopen hC).2.comp_continuous continuous_mul |>.comp (· = 0) |> fun h => by
    convert h using 1; funext z; exact propext (Set.ext_iff.1 (LocallyConstant.ofIsClopen_fiber_zero hC) _).symm)).eventually_eq 1
  obtain ⟨O, o1, o2⟩ : ∃ O ∈ nhds (1 : F), ∀ v : Fin j → F, (∀ i, v i ∈ O) → ∀ t, (t * v ∈ C ↔ t ∈ C) := by
    rw [nhds_pi, Filter.Eventually, Filter.mem_pi] at lc
    obtain ⟨I, -, T, a, b⟩ := lc
    exact ⟨⋂ i, T i, Filter.iInter_mem.2 a, fun v h t => by simpa using congrFun (b fun i _ => Set.mem_iInter.1 (h i) i) t⟩
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds o1
  have := finite_quotient_openNormalSubgroup V
  have := V.isNormal'
  have := fin (F ⧸ V.toSubgroup)
  let U : OpenNormalSubgroup F := ⟨⟨⨅ t : {t : F →* F ⧸ V.toSubgroup // IsLocallyConstant t}, t.1.ker, by
    convert isOpen_iInter_of_finite fun t : {t : F →* F ⧸ V.toSubgroup // IsLocallyConstant t} => t.2.isOpen_fiber 1 using 1; exact Subgroup.coe_iInf⟩, Subgroup.normal_iInf_normal fun _ => inferInstance⟩
  have us : ∀ x, ∀ q ∈ U.toSubgroup, σ x q ∈ U.toSubgroup := fun x q h => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 h ⟨t.1.comp (σ x).toMonoidHom, t.2.comp_continuous (c x)⟩
  have := finite_quotient_openNormalSubgroup U
  have := U.isNormal'
  have : QuotientAction G U.toSubgroup := ⟨fun x a b h => by simpa [e] using us x _ h⟩
  let ω := toPermHom G (F ⧸ U.toSubgroup)
  have ks : ω.ker ≤ stabilizer G C := fun x h => Set.ext fun t => by
    obtain ⟨t, rfl⟩ := MulAction.surjective x t
    rw [Set.smul_mem_smul_set_iff, ← o2 (t⁻¹ * x • t) (fun i => hV _ (Eq.symm ?_)) t, mul_inv_cancel_left]
    exact Subgroup.mem_iInf.1 (QuotientGroup.eq.1 (Equiv.congr_fun h (t i : F ⧸ U.toSubgroup)).symm) ⟨_, isLocallyConstant_quotient_mk_openNormalSubgroup V⟩
  refine ⟨fun z => Subgroup.FiniteIndex.index_ne_zero (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le ks)), Nat.card (Equiv.Perm (F ⧸ U.toSubgroup)), fun x hx => ks ?_⟩
  have pg := isPGroup_quotient_of_Pp S.pro U
  have m : U.toSubgroup.map (σ x).toMonoidHom = U.toSubgroup := le_antisymm (by rintro _ ⟨q, a, rfl⟩; exact us x q a) fun q a => ⟨_, us x⁻¹ q a, show s x (s x⁻¹ q) = q by simp⟩
  let α : MulAut (F ⧸ U.toSubgroup) := QuotientGroup.congr _ _ (σ x) m
  obtain ⟨a, ha⟩ := hall_exists_pow_prime_pow_eq_one_of_isPGroup pg α fun t q => by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    have := DFunLike.congr_fun (congrArg Subtype.val (Equiv.congr_fun hx ⟨t.comp (QuotientGroup.mk' _), (isLocallyConstant_quotient_mk_openNormalSubgroup U).comp t⟩)) (σ x q)
    exact this.symm.trans (congrArg (fun z : F => t z) (show s x⁻¹ (s x q) = q by simp))
  have pw : ∀ (m : ℕ) (q : F), (α ^ m) q = (s (x ^ m) q :) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => exact fun q => by rw [pow_succ, pow_succ, map_mul]; exact ih _
  obtain ⟨b, hb⟩ := pg (l (x ^ p ^ a))
  have : ω x ^ p ^ (a + b) = 1 := by
    rw [pow_add, pow_mul, ← map_pow, show ω (x ^ p ^ a) = toPermHom (F ⧸ U.toSubgroup) _ (l (x ^ p ^ a)) from Equiv.ext fun q => ?_, ← map_pow, hb, map_one]
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    have := pw (p ^ a) q
    rw [ha] at this
    change (((x ^ p ^ a) • q : F) : F ⧸ U.toSubgroup) = (l (x ^ p ^ a) : F ⧸ U.toSubgroup) * q
    rw [e, QuotientGroup.mk_mul]; exact congrArg _ this.symm
  obtain ⟨d, -, hd⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one this)
  rw [MonoidHom.mem_ker, map_pow, ← orderOf_dvd_iff_pow_eq_one, hd]
  exact pow_dvd_pow p ((Nat.lt_pow_self hp.out.one_lt).le.trans (hd ▸ orderOf_le_card))
theorem layersStatement_holds : LayersStatement := by
  intro p _ F Q _ _ _ _ _ _ la ac Γ j ⟨_, _, cl, lc, nj⟩
  have := profinite_of_isClosed_subgroup _ (cl (j + 1))
  have := Γ.no (j + 1)
  let f : Γ.H (j + 1) →* Multiplicative (TestFunctionFunctional p (Fin (j + 1) → F)) := MonoidHom.mk' (fun b => ofAdd (Γ.pr _ b)) fun a b => funext fun k => funext fun φ => Γ.mul _ k φ _ a.2 _ b.2
  have kf : ∀ b, f b = 1 ↔ b.1 ∈ Γ.H (j + 2) := fun b => ((Γ.ker _ _ b.2).trans ⟨fun h => funext fun k => funext (h k), fun h k φ => congrFun (congrFun h k) φ⟩).symm
  obtain ⟨N, gN, _, _, ν, h1, h2⟩ := exists_profinite_quotient_ker_eq f.ker inferInstance (by
    convert (cl (j + 2)).preimage continuous_subtype_val using 1; exact Set.ext kf)
  let μ := ν.toMonoidHom.liftOfSurjective h1 ⟨f, h2.le⟩
  have hμ : ∀ b, μ (ν b) = f b := fun b => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ b
  have mi : Function.Injective μ := (injective_iff_map_eq_one μ).2 (h1.forall.2 fun b h => h2.ge ((hμ b).symm.trans h))
  choose a a1 a2 using fun z : Q => exists_continuous_monoidHom_lift_of_surjective ν.toMonoidHom ν.continuous h1 (ν.toMonoidHom.comp (MulAut.conjNormal z).toMonoidHom)
    (ν.continuous.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)) fun b h =>
      h2.ge ((kf _).2 ((Γ.no _).conj_mem _ ((kf b).1 (h2.le h)) z))
  have a2 : ∀ z b, a z (ν b) = ν (MulAut.conjNormal z b) := a2
  have am : ∀ y z x, a (y * z) x = a y (a z x) := fun y z => h1.forall.2 fun b => by simp [a2]
  have a0 : ∀ x, a 1 x = x := h1.forall.2 fun b => by simp [a2]
  have q := ν.continuous.isClosedMap.isQuotientMap ν.continuous h1
  refine ⟨N, { gN with mul_comm := fun x y => mi (by rw [map_mul, map_mul, mul_comm]) }, _, ‹_›,
    MonoidHom.mk' (fun z => ⟨⟨a z, a z⁻¹, fun x => by rw [← am, inv_mul_cancel, a0], fun x => by rw [← am, mul_inv_cancel, a0]⟩, map_mul _⟩) fun y z => MulEquiv.ext (am y z),
    fun x => toAdd (μ x), ν, ⟨mi, map_mul μ, fun m => (nj j m).trans ⟨fun ⟨b, u, v⟩ => ⟨ν ⟨b, u⟩, (hμ _).trans v⟩, fun h => ?_⟩, fun k φ s => q.isOpen_preimage.1 ?_,
      fun z => h1.forall.2 fun b k φ ψ h => ?_⟩, h1, ?_, hμ, fun z b b' h => (congrArg ν (Subtype.ext h)).trans (a2 z b).symm⟩
  · obtain ⟨b, h⟩ := h1.exists.1 h
    exact ⟨b, b.2, (hμ b).symm.trans h⟩
  · convert lc _ k φ s using 1
    ext b; change toAdd (μ (ν b)) k φ ∈ s ↔ _; rw [hμ]; rfl
  · change toAdd (μ (a z (ν b))) k φ = toAdd (μ (ν b)) k ψ
    rw [a2, hμ, hμ]; exact Γ.cj z _ _ b.2 k φ ψ h
  · have c := (continuous_id (X := Q)).prodMap ν.continuous
    rw [(c.isClosedMap.isQuotientMap c (Function.surjective_id.prodMap h1)).continuous_iff]
    exact (ν.continuous.comp (f := fun z : Q × Γ.H (j + 1) => MulAut.conjNormal z.1 z.2)
      (((continuous_fst.mul continuous_snd.subtype_val).mul continuous_fst.inv).subtype_mk _)).congr fun z => (a2 _ _).symm
end ProPGrothendieck.MarkedExtensions₂
