import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function IntermediateField ProPGrothendieck.CurveTowers
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} {Y : LocalTripod X ι} {F : Type} [Field F] [Algebra (Qb p) F] [IsAlgClosed F] {u : F} {r : Ge (Qb p)⟮u⟯ →* Y.D} {O : Subgroup P} {ψ : O →* ℂ_[p]} {A : Set P}
theorem exists_rootOfUnity_scalar_eq (fd : IsTripodField Y u r) (op : IsOpen (O : Set P)) (lc : IsLocallyConstant ψ) (j : Y.D →* O) (hj : ∀ d, (j d).1 = Y.i d) (kp : ActsAsFieldMapsNearOne ψ Y A r) (uq : LineGermUnique X ι ψ A) (sp : VanishingCrossedHoms X ψ (Set.range Y.i ∪ A) ⊆ VanishingCrossedHoms X ψ O)
    (c0 : ψ (j (Y.c 0)) ≠ 1) {e} (m : e ∈ characterStabilizer₅ X ψ) {γ} (R : isLiftFixingParameter ι u γ (X.π e)) (pw : ∀ S : Finset F, ∃ n ≠ 0, ∀ m : ℕ, ∀ z ∈ S, (γ ^ (n * m)) z = z) {α : MulAut Y.D} (ca : Continuous α)
    (k : ∀ d, ψ (j (α d)) = ψ (j d)) (xr : ActsByRelation r γ fun d d' => d' = α d) {f} (w : f ∈ VanishingCrossedHoms X ψ A) : ∃ μ ξ, IsOfFinOrder ξ ∧ IsEigenclass₂ X ψ f e (ξ * μ) ∧ ∀ d, ψ (j d) = 1 → f (j (α d)) = μ * f (j d) := by
  classical
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have cj : Continuous j := continuous_induced_rng.2 (Y.i.continuous.congr fun d => (hj d).symm)
  have kill : ∀ f ∈ VanishingCrossedHoms X ψ A, (∀ d, ψ (j d) = 1 → f (j d) = 0) → ∀ y, ψ y = 1 → f y = 0 := fun f w z y o => (sp ⟨w.1, by
    rintro y ((⟨d, a⟩ | a) | a) o
    · obtain rfl : j d = y := Subtype.ext ((hj d).trans a)
      exact z d o
    exacts [w.2 y (.inl a) o, w.2 y (.inr a) o]⟩).2 y (.inl y.2) o
  by_cases z : ∀ d, ψ (j d) = 1 → f (j d) = 0
  · exact ⟨0, 1, IsOfFinOrder.one, fun x y c o => by simp [kill f w z y ((m.2 x y c).trans o)], fun d o => by simp [z _ ((k d).trans o)]⟩
  push Not at z
  obtain ⟨C, mc⟩ := fd.1
  obtain ⟨d₀, d1, d2⟩ := z
  obtain ⟨s₀, rfl⟩ := mc.2.2.1 d₀
  let φ := ψ.comp j
  have lφ : IsLocallyConstant φ := lc.comp_continuous cj
  have zc : ∀ f ∈ ContinuousTwistedCocycles ψ, f ∘ j ∈ ContinuousTwistedCocycles φ := fun f a => Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ a).1.comp cj, fun x y => by simp [(continuous_and_cocycle_of_mem_Zc₂ a).2, φ]⟩
  have sc : ∀ δ (β : MulAut Y.D), Continuous β → (∀ d, φ (β d) = φ d) → (ActsByRelation r δ fun d d' => d' = β d) → ∃ μ ≠ 0, ringAutScalarCondition r φ (f ∘ j) δ μ ∧ ∀ d, φ d = 1 → f (j (β d)) = μ * f (j d) := fun δ β a b c =>
    (exists_ne_zero_scale_on_ker_of_aut Y.T lφ.continuous c0 (zc f w.1) d1 d2 a b).imp fun μ o => ⟨o.1, fun s => (c s).imp fun v t => ⟨t.1, by rw [show r v = β (r s) from t.2]; exact ⟨b _, o.2 _⟩⟩, o.2⟩
  obtain ⟨μ, μ0, Sγ, hμ⟩ := sc γ α ca k xr
  obtain ⟨S, hS⟩ := kp f w
  replace hS : ∀ᶠ x in 𝓝 (1 : E), ∀ δ, (∀ z ∈ S, δ z = z) → isLiftFixingParameter ι u δ (X.π x) → ∃ μ, IsEigenclass₂ X ψ f x μ ∧ scalesOnKernel r φ (f ∘ j) δ μ := hS.mono fun x o δ a b =>
    (o δ a b.2).imp fun μ t => ⟨t.1, fun s => (t.2 s).imp fun v q => ⟨q.1, q.2 _ _ (hj _) (hj _)⟩⟩
  have wu := fun δ x y => scalesOnKernel_unique (r := r) (φ := φ) (g := f ∘ j) (γ := δ) (x := x) (y := y) d1 d2
  have eu : ∀ x a b, KernelConj X x (j (r s₀)) ∈ O → IsEigenclass₂ X ψ f x a → IsEigenclass₂ X ψ f x b → a = b := fun x a b o s t =>
    mul_right_cancel₀ d2 ((s _ ⟨_, o⟩ ((conj_relation_iff_eq_action X).2 rfl) d1).symm.trans (t _ ⟨_, o⟩ ((conj_relation_iff_eq_action X).2 rfl) d1))
  obtain ⟨τ, t1, t2, t3⟩ := k2_tau m
  have w' : f ∘ τ ∈ VanishingCrossedHoms X ψ ∅ := ⟨Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ w.1).1.comp t1, fun x y => by simp [(continuous_and_cocycle_of_mem_Zc₂ w.1).2, t2]⟩, fun y a o =>
    w.2 _ (.inr (mem_cusp_groups_of_conj X e y (τ y) (t3 y) (a.resolve_left id))) ((t2 y).trans o)⟩
  have tπ := X.π.continuous.tendsto' 1 1 (map_one X.π)
  have n1 : ∀ᶠ x in 𝓝 (1 : E), KernelConj X x (j (r s₀)) ∈ O := ((continuous_kernelConj_apply X continuous_id continuous_const).tendsto' 1 (j (r s₀)).1 (by simp)).eventually (op.mem_nhds (j _).2)
  have n2 : ∀ᶠ x in 𝓝 (1 : E), ∀ i, φ (Y.T.c i (ofAdd (cy p K Ω (X.π x) : ℤ_[p]))) = φ (Y.c i) := eventually_all.2 fun i => by
    have cc : Continuous (cy p K Ω) := cyclotomicCharacter.continuous p K Ω
    have c : Continuous fun x : E => Y.T.c i (ofAdd (cy p K Ω (X.π x) : ℤ_[p])) := (Y.T.c i).continuous.comp (continuous_ofAdd.comp (Units.continuous_val.comp (cc.comp X.π.continuous)))
    simpa [LocalTripod.c] using (lφ.comp_continuous c).eventually_eq 1
  have n3 := ((show Continuous fun x : E => e * x * e⁻¹ by fun_prop).tendsto' 1 1 (by simp)).eventually hS
  have n4 := tπ.eventually ((exists_isLiftFixingParameter ι (k1_tr fd) mc.1.2.2.2.1).1 (S ∪ S.image γ.symm))
  have gm : ∀ᶠ x in 𝓝 (1 : E), ∀ a, IsEigenclass₂ X ψ f x a → IsEigenclass₂ X ψ (f ∘ τ) x a := by
    filter_upwards [hS, n1, n2, n3, n4] with x h0 h1 h2 h3 ⟨δ, Rδ, fx⟩ a ea
    obtain ⟨β, cβ, kβ, xβ⟩ := exists_mulAut_isConj_cy_of_lift fd Rδ
    obtain ⟨b, -, Sδ, -⟩ := sc δ β cβ (character_aut_eq_of_generators Y.T lφ.continuous cβ fun i => (isConj_iff_eq.1 (φ.map_isConj (kβ i))).symm.trans (h2 i)) xβ
    obtain ⟨a1, e1, w1⟩ := h0 δ (fun z o => fx z (Finset.mem_union_left _ o)) Rδ
    obtain ⟨a2, e2, w2⟩ := h3 (γ * δ * γ⁻¹) (fun z o => (congrArg γ (fx _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ o)))).trans (γ.apply_symm_apply z))
      (by rw [map_mul, map_mul, map_inv]; exact isLiftFixingParameter_mul (isLiftFixingParameter_mul R Rδ) (isLiftFixingParameter_inv R))
    have q := scalesOnKernel_mul w2 Sγ
    rw [inv_mul_cancel_right] at q
    obtain rfl : a2 = a := by
      rw [eu x _ _ h1 ea e1, wu _ _ _ w1 (scalesOnKernel_of_kabS Sδ)]
      exact mul_right_cancel₀ μ0 ((wu _ _ _ q (scalesOnKernel_mul (scalesOnKernel_of_kabS Sγ) Sδ)).trans (mul_comm _ _))
    exact fun y y' c o => e2 (τ y) (τ y') (k2_cm X (k2_cm X (t3 y') c) ((k2_ci X).2 (t3 y))) ((t2 y).trans o)
  have wA := uq f ⟨w, fun o => d2 (o.2 _ (.inl (j _).2) d1)⟩ _ w' ((continuous_fst.tendsto' 1 1 rfl).eventually gm |>.mono fun z o _ => o)
  obtain ⟨ν, hν⟩ := crossedHom_proportional_on_ker Y.T lφ.continuous c0 (zc f w.1) d1 d2 (zc _ wA.1)
  have eν : IsEigenclass₂ X ψ f e ν := fun x y c o => by
    obtain rfl : τ x = y := Subtype.ext (((conj_relation_iff_eq_action X).1 (t3 x)).trans ((conj_relation_iff_eq_action X).1 c).symm)
    exact sub_eq_zero.1 (kill (f ∘ τ - ν • f) ⟨sub_mem wA.1 (Submodule.smul_mem _ _ w.1), fun y a o => by simp only [Pi.sub_apply, Pi.smul_apply, wA.2 y a o, w.2 y a o, smul_zero, sub_zero]⟩ (fun d o => sub_eq_zero.2 (hν d o)) x o)
  obtain ⟨a, a0, ha⟩ := exists_forall_pow_mul_of_eventually_nhds_one e (hS.and n1)
  obtain ⟨b, b0, hb⟩ := pw S
  obtain ⟨c, c1, c2⟩ := (ha b).1 (γ ^ (a * b)) (mul_comm a b ▸ hb a) (map_pow X.π e _ ▸ isLiftFixingParameter_pow R _)
  refine ⟨μ, ν / μ, isOfFinOrder_iff_pow_eq_one.2 ⟨a * b, by positivity, ?_⟩, by rwa [div_mul_cancel₀ _ μ0], hμ⟩
  rw [div_pow, eu _ _ _ (ha b).2 (ei_pow_of_mem_characterStabilizer m eν _) c1, wu _ _ _ c2 (scalesOnKernel_pow Sγ _), div_self (pow_ne_zero _ μ0)]
theorem singleTripodScalar_of (id : FirstTripodClaim) (k0 : K0) (ks : LinePreservedNearOne) (kg : SecondTripodClaim) : SingleTripodScalar := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 gn ι Y h O l R a fr lx fq
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  obtain ⟨F, _, _, _, u, r, fd⟩ := k0 p g n K Ω P E X p2 gn ι Y
  obtain ⟨v, ⟨e₀, b₀⟩, hv⟩ := (fq.and_eventually (ks p g n K Ω P E X p2 gn ι Y h O l R a fr lx F u r fd)).exists
  obtain ⟨t, ht⟩ := hv e₀ (v + 1) b₀ v.lt_succ_self
  obtain ⟨c, hc⟩ := ht.exists
  have uq := kg p g n K Ω P E X p2 gn ι Y h O l R a fr
  obtain ⟨i₀, -⟩ := (fr.pc 0).2.2.1
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i₀.pos.ne'
  obtain ⟨𝓖, z, q⟩ := id.2 p h (fun i => e₀ i + p ^ (v + 1) * t i + p ^ c * (0 : Fin (h + 1) → ℕ) i) c
  refine ⟨𝓖, z, fun e ce fx => ?_⟩
  obtain ⟨C, mc⟩ := fd.1
  obtain ⟨γ, Rγ, pw⟩ := (exists_isLiftFixingParameter ι (k1_tr fd) mc.1.2.2.2.1).2 (X.π e)
  obtain ⟨α, ca, kα, xr⟩ := exists_mulAut_isConj_cy_of_lift fd Rγ
  rw [ce] at kα
  replace kα : ∀ k, IsConj (Y.c k) (α (Y.c k)) := kα
  obtain ⟨b, hb⟩ := isConj_iff.1 (kα 0).symm
  let j : Y.D →* O := Y.i.toMonoidHom.codRestrict O fun d => fr.op.2.2.1 ⟨d, rfl⟩
  have cj : Continuous j := Y.i.continuous.subtype_mk _
  refine ⟨⟨(MulAut.conj b * α).toMonoidHom, (continuous_const.mul ca).mul continuous_const⟩, hb, (kα 1).trans (isConj_iff.2 ⟨b, rfl⟩), ?_⟩
  obtain ⟨S, s1, s2⟩ := fr.sp
  have a0 : l (j (Y.c 0)) ≠ 1 := fun o => fr.li.ne_zero 0 (funext fun i => by
    have := congrFun (congrArg toAdd ((fr.op.2.2.2 0 _ rfl).symm.trans o)) i
    simpa using this)
  filter_upwards [q _ (hc 0), q _ (uq _ _), z.2.1, z.2.2 _ a0, (eventually_all_finset S).2 fun y m => z.2.2 y (s1 y m)] with ω kp uq ch c0 sp f w
  have lc : IsLocallyConstant (ω.comp l) := (show IsLocallyConstant ω from ch).comp_continuous fr.op.2.1
  have lφ : IsLocallyConstant ((ω.comp l).comp j) := lc.comp_continuous cj
  have k := character_aut_eq_of_generators Y.T lφ.continuous ca fun i => (isConj_iff_eq.1 (((ω.comp l).comp j).map_isConj (kα i))).symm
  obtain ⟨μ, ξ, fo, ei, hμ⟩ := exists_rootOfUnity_scalar_eq fd fr.op.1 lc j (fun _ => rfl) kp uq (s2 ω ch (by rintro _ rfl; exact map_one ω) sp).1 c0 ⟨fx.1, fun x y o => congrArg ω (fx.2 x y o)⟩ Rγ pw ca k xr w
  obtain ⟨m, m0, hm⟩ := exists_forall_pow_mul_of_eventually_nhds_one b⁻¹ (lφ.eventually_eq 1)
  have fb : IsOfFinOrder (ω (l (j b⁻¹))) := isOfFinOrder_iff_pow_eq_one.2 ⟨m, by positivity, by simpa using hm 1⟩
  refine ⟨ω (l (j b)) * μ, ξ * ω (l (j b⁻¹)), fo.mul fb, ?_, fun d x y hx hy o => ?_⟩
  · rwa [mul_assoc, ← mul_assoc (ω _), ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, map_one, one_mul]
  obtain rfl : j d = x := Subtype.ext hx.symm
  obtain rfl : j (b * α d * b⁻¹) = y := Subtype.ext hy.symm
  rw [mul_assoc (ω _), ← hμ d o, map_mul, map_mul, map_inv]
  exact (crossedHom_restrict_ker_equivariant w.1).2 (j b) ⟨j (α d), (k d).trans o⟩
theorem severalTripods_and_singleTripodScalar (id : FirstTripodClaim) (k0 : K0) (ks : LinePreservedNearOne) : SeveralTripodsClaim ∧ (SecondTripodClaim → SingleTripodScalar) := ⟨severalTripodsClaim_of_lemmas id k0 ks, singleTripodScalar_of id k0 ks⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
