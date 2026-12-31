import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
namespace ArtinAllFields.CyclicPatchedModules.LocalRingTheory
open ArtinSoluble IsLocalRing Fld.Lev Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N q r : ℕ} {R U G : Type} [CommRing R] [CommGroup U] [CommGroup G]

variable (p q) in
structure Bas (b : Fin (r + 1) → U) : Prop where
  order : orderOf (b 0) = q
  gen : ∀ M : Submonoid U, (∀ i, b i ∈ M) → (∀ w, w ^ p ∈ M) → ∀ a, a ∈ M
  dual : ∀ a k, (a = 0 → q = p ^ k) → ∃ c : U →* Multiplicative (ZMod (p ^ k)), c (b a) = .ofAdd 1 ∧ ∀ i ≠ a, c (b i) = 1

theorem bas_of_equiv [NeZero q] (e : Multiplicative (ZMod q × (Fin r → ℤ_[p])) ≃* U) :
    Bas p q (Fin.cons (e (.ofAdd (1, 0))) fun a => e (.ofAdd (0, Pi.single a 1))) := by
  refine ⟨by simp [Prod.addOrderOf], fun M h1 h2 a => ?_, Fin.cases (fun k h => ?_) fun a k _ => ?_⟩
  · obtain ⟨⟨z, v⟩, rfl⟩ := (e.surjective.comp Multiplicative.ofAdd.surjective) a
    choose w hw using fun i => Ideal.mem_span_singleton.1 ((v i).appr_spec 1)
    convert mul_mem (mul_mem (pow_mem (h1 0) z.val) (M.prod_mem (t := .univ) fun (i : Fin r) _ => pow_mem (h1 i.succ) ((v i).appr 1)))
      (h2 (e (.ofAdd (0, w)))) using 1
    simp only [Fin.cons_zero, Fin.cons_succ, ← map_pow, ← map_prod, ← map_mul, ← ofAdd_nsmul, ← ofAdd_sum, ← ofAdd_add, comp_apply]
    congr 2
    ext i
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Pi.single_apply]; linear_combination hw i
  · obtain rfl := h rfl
    exact ⟨.mk' (fun u => .ofAdd (e.symm u).toAdd.1) (by simp), by simp, Fin.cases (by simp) (by simp)⟩
  · exact ⟨.mk' (fun u => .ofAdd (PadicInt.toZModPow k ((e.symm u).toAdd.2 a))) (by simp), by simp, Fin.cases (by simp) (by simp +contextual)⟩

theorem q_ne (F : Fld E) : NeZero F.q := ⟨fun h => F.cast_q_ne_zero (by simp [h])⟩

theorem exists_bas {b : Fin (r + 1) → S.H} (h : S.IsUBasis b) : ∃ b' : Fin (r + 1) → S.U, Bas p F.q b' ∧ b = fun i => (b' i).1 :=
  have := q_ne F
  let ⟨e, h0, h1⟩ := h
  ⟨_, bas_of_equiv e.toMulEquiv, funext (Fin.cases h0 h1)⟩

theorem Bas.cocycle [IsLocalRing R] {b : Fin (r + 1) → U} (h : Bas p q b) {M : Type} [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (hp : (p : R) ∈ maximalIdeal R) (f : U → M) (hf : ∀ a c, ∃ x ∈ maximalIdeal R, f (a * c) - (f a + f c) = x • f c) (a) :
    f a ∈ Submodule.span R (Set.range fun i => f (b i)) := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (N' := .span R (.range f)) (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) ?_
    (Submodule.subset_span ⟨a, rfl⟩)
  set P := Submodule.span R (Set.range fun i => f (b i)) ⊔ maximalIdeal R • .span R (.range f)
  have k {x} (hx : x ∈ maximalIdeal R) (c) : x • f c ∈ P := Submodule.mem_sup_right (Submodule.smul_mem_smul hx (Submodule.subset_span ⟨c, rfl⟩))
  let φ : U →* Multiplicative (M ⧸ P) := .mk' (fun a => .ofAdd (P.mkQ (f a))) fun a c =>
    let ⟨x, hx, e⟩ := hf a c; (Submodule.Quotient.eq P).2 (e ▸ k hx c)
  have e (a) : φ a = 1 ↔ f a ∈ P := Submodule.Quotient.mk_eq_zero P
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => (e a).1 (h.gen (MonoidHom.mker φ)
    (fun i => (e _).2 (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))) (fun w => (φ.map_pow w p).trans ?_) a))
  exact (Submodule.Quotient.mk_eq_zero P).2 (show p • f w ∈ P from Nat.cast_smul_eq_nsmul R p (f w) ▸ k hp w)

theorem exists_retraction (h : S.HasSplitArtinAndInjectiveUnits) : ∃ ρ : S.H →* S.U, ∀ a : S.U, ρ a = a :=
  ⟨.mk' (fun a => ⟨a / S.sec (S.art a), S.mem_U.2 (by simp [h.artin_section])⟩) fun a b => by simp [div_mul_div_comm], fun a => by simp [S.mem_U.1 a.2]⟩

theorem finOrder {σ : G} (h : orderOf σ = F.q) : IsOfFinOrder σ := orderOf_ne_zero_iff.1 (h ▸ (q_ne F).1)

theorem exists_pow (hS : S.Ample) {σ : S.U} (h : orderOf σ = F.q) {a : S.H} (ha : a ∈ S.U) (fin : IsOfFinOrder a) : ∃ k : ℕ, σ.1 ^ k = a := by
  obtain ⟨s, -, o, gen, -⟩ := Fld.Lev.Ample.exists_root hS
  rw [← Subgroup.orderOf_coe] at h
  have : Finite (Subgroup.zpowers s) := (finOrder o).finite_zpowers
  have := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 (gen σ σ.2 (finOrder h))) (by rw [Nat.card_zpowers, Nat.card_zpowers, o, h])
  exact (finOrder h).mem_powers_iff_mem_zpowers.2 (this.ge (gen a ha fin))

theorem isPGroup {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [Finite G] (k : G →* Γ) (h : ∀ g, k g = 1 → g = 1) : IsPGroup p G :=
  fun g => (IsFiniteZpModule.exists_pow_eq_one (p := p) (k.isOfFinOrder (isOfFinOrder_of_finite g))).imp fun _ e => h _ ((k.map_pow ..).trans e)

structure IsDiagonalComplement (k : G →* S.Tor N) : Prop where
  finite : Finite G
  inj : ∀ g, ∀ a ∈ S.U, (∀ i, k g i = a) → g = 1
  surj : ∀ t : S.Tor N, (∀ i, IsOfFinOrder (t i)) → ∃ g, ∃ a ∈ S.U, ∀ i, t i = k g i * a

variable (S N) in
noncomputable def lastTors : CommGroup.torsion S.LevelClassGroup →* S.Tor (N + 1) := (S.glob (Fin.last N)).toMonoidHom.comp (Subgroup.subtype _)
theorem lastTors_apply (c) : lastTors S N c = S.emb (Fin.last N) (S.sec c) := rfl

theorem isDiagonalComplement_one (h : S.HasSplitArtinAndInjectiveUnits) : IsDiagonalComplement (lastTors S 0) := by
  refine ⟨inferInstance, fun g a ha e => ?_, fun t ht => ⟨⟨S.art (t 0), S.art.toMonoidHom.isOfFinOrder (ht 0)⟩, t 0 / S.sec (S.art (t 0)), ?_, ?_⟩⟩
  · simpa [← e 0, mem_U, lastTors_apply, Sd.emb_apply, h.artin_section] using ha
  · simp [mem_U, h.artin_section]
  · simp [lastTors_apply, Sd.emb_apply]

theorem IsDiagonalComplement.succ {k : G →* S.Tor (N + 1)} (h : IsDiagonalComplement k) (hS : S.Ample) {σ : S.U} (hσ : orderOf σ = F.q) :
    ∃ s : Multiplicative (ZMod F.q) →* S.Tor (N + 2), s (.ofAdd 1) = S.emb (Fin.last _) σ ∧
      IsDiagonalComplement (((lastTors S _).coprod ((S.trunc _).toMonoidHom.comp k)).coprod s) := by
  have := q_ne F
  have := h.finite
  have hU := Fld.Lev.Ample.hypU hS
  have o := (Subgroup.orderOf_coe σ).trans hσ
  have md (n : ℕ) : σ.1 ^ (n % F.q) = σ.1 ^ n := o ▸ pow_mod_orderOf _ _
  obtain ⟨s, hs⟩ : ∃ s : Multiplicative (ZMod F.q) →* S.H, ∀ n : ℕ, s (.ofAdd n) = σ.1 ^ n :=
    ⟨.mk' (fun z => σ.1 ^ z.toAdd.val) (by simp [ZMod.val_add, md, pow_add]), by simp [md]⟩
  refine ⟨(S.emb (Fin.last _)).toMonoidHom.comp s, congrArg (S.emb _) (by simpa using hs 1), inferInstance, ?_, fun t ht => ?_⟩
  · rintro ⟨⟨c, g⟩, z⟩ a ha e
    obtain ⟨n, rfl⟩ := (Multiplicative.ofAdd.surjective.comp ZMod.natCast_zmod_surjective) z
    obtain ⟨e1, e2⟩ : (∀ i, k g i = a) ∧ S.sec c * σ.1 ^ n = a := by
      simpa [lastTors_apply, Sd.emb_apply, Sd.trunc_apply, hs] using Fin.forall_fin_succ'.1 e
    obtain rfl := h.inj g a ha e1
    obtain rfl : 1 = a := by simpa using e1 0
    obtain rfl : c = 1 := by simpa [hU.artin_section, S.mem_U.1 σ.2] using congrArg S.art e2
    have : F.q ∣ n := o ▸ orderOf_dvd_of_pow_eq_one (by simpa using e2)
    simpa [ZMod.natCast_eq_zero_iff]
  · obtain ⟨g, a, ha, e⟩ := h.surj _ fun i => ht i.castSucc
    have fa : a ∈ CommGroup.torsion S.H := (mul_mem_cancel_left (H := CommGroup.torsion S.H) (x := k g 0)
      ((k.isOfFinOrder (isOfFinOrder_of_finite g)).apply 0)).1 (e 0 ▸ ht _)
    obtain ⟨w, fw, hw⟩ : ∃ w ∈ CommGroup.torsion S.H, t (Fin.last _) = w * a := ⟨_, Subgroup.div_mem _ (ht _) fa, (div_mul_cancel _ _).symm⟩
    have fc := S.art.toMonoidHom.isOfFinOrder fw
    obtain ⟨n, hn⟩ := exists_pow hS hσ (a := w / S.sec (S.art w)) (by simp [mem_U, hU.artin_section])
      (Subgroup.div_mem _ fw (S.sec.toMonoidHom.isOfFinOrder fc))
    exact ⟨((⟨S.art w, fc⟩, g), .ofAdd n), a, ha, Fin.forall_fin_succ'.2 (by simp [lastTors_apply, Sd.emb_apply, Sd.trunc_apply, hs, hn, hw, e])⟩

theorem exists_isDiagonalComplement (hS : S.Ample) {σ : S.U} (hσ : orderOf σ = F.q) : ∀ N, ∃ (G : Type) (_ : CommGroup G) (k : G →* S.Tor (N + 1)), IsDiagonalComplement k
  | 0 => ⟨_, _, _, isDiagonalComplement_one (Fld.Lev.Ample.hypU hS)⟩
  | N + 1 => let ⟨_, _, _, h⟩ := exists_isDiagonalComplement hS hσ N; let ⟨_, _, h⟩ := h.succ hS hσ; ⟨_, _, _, h⟩

theorem flat_transport (e : G ≃* U) {f : MonoidAlgebra ℤ U →+* R} (fl : f.Flat) :
    ∃ f' : MonoidAlgebra ℤ G →+* R, f'.Flat ∧ ∀ g, f' (.single g 1) = f (.single (e g) 1) :=
  ⟨f.comp (MonoidAlgebra.domCongr ℤ ℤ e).toRingEquiv.toRingHom, .comp (.of_bijective (RingEquiv.bijective _)) fl, by simp⟩

theorem flatOver_iff {𝔞 : Ideal R} {χ : G →* R} :
    FlatOver 𝔞 χ ↔ ∃ f : MonoidAlgebra ℤ G →+* R ⧸ 𝔞, f.Flat ∧ ∀ g, f (.single g 1) = Ideal.Quotient.mk _ (χ g) := by
  refine ⟨fun h => ⟨_, h, by simp⟩, fun ⟨f, h, e⟩ => ?_⟩
  rw [FlatOver]
  convert h
  exact MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext (by simp [e]))

theorem IsDiagonalComplement.torsFlat {k : G →* S.Tor N} (h : IsDiagonalComplement k) (δ : S.Tor N →* R) (𝔞 : Ideal R) :
    (TorsFlat S δ 𝔞 → FlatOver 𝔞 (δ.comp k)) ∧ ((∀ a ∈ S.U, δ (fun _ => a) - 1 ∈ 𝔞) → FlatOver 𝔞 (δ.comp k) → TorsFlat S δ 𝔞) := by
  have := h.finite
  let D := (S.U.map (Pi.constMonoidHom (Fin N) S.H)).subgroupOf (CommGroup.torsion (S.Tor N))
  let φ := (QuotientGroup.mk' D).comp (k.codRestrict (CommGroup.torsion (S.Tor N)) fun g => k.isOfFinOrder (isOfFinOrder_of_finite g))
  have H (t : CommGroup.torsion (S.Tor N)) : ∃ g, φ g = QuotientGroup.mk t ∧ ∃ a ∈ S.U, t.1 = k g * fun _ => a :=
    let ⟨g, a, ha, e⟩ := h.surj t (IsOfFinOrder.apply t.2)
    ⟨g, QuotientGroup.eq.2 ⟨a, ha, funext fun i => eq_inv_mul_of_mul_eq (e i).symm⟩, a, ha, funext e⟩
  let e := MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one φ).2 fun g e =>
    let ⟨a, ha, e⟩ := (QuotientGroup.eq_one_iff _).1 e; h.inj g a ha (congrFun e.symm), QuotientGroup.mk_surjective.forall.2 fun t => (H t).imp fun _ h => h.1⟩
  rw [flatOver_iff]
  refine ⟨fun ⟨f, fl, hf⟩ => (flat_transport e fl).imp fun _ h => ⟨h.1, fun g => (h.2 g).trans (hf _)⟩,
    fun c ⟨f, fl, hf⟩ => (flat_transport e.symm fl).imp fun _ h => ⟨h.1, fun t => ((h.2 _).trans (hf _)).trans ?_⟩⟩
  obtain ⟨g, e1, a, ha, e2⟩ := H t
  rw [e.symm_apply_eq.2 e1.symm, e2, map_mul, map_mul, Ideal.Quotient.eq.2 (c a ha)]
  simp

open Iwasawa PointAux in
theorem exists_iwasawa_eq_mom [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p R] (φ : C(G, ℤ_[p]) →+ R) : ∃ μ : Iwasawa R G, ∀ f, φ f = measureIntegral μ f := by
  classical
  have ex {U : OpenSubgroup G} {x y : Level R U} (h : ∀ c, riemannSum₂ c x = riemannSum₂ c y) : x = y := by
    have : ∀ (x : Level R U) g, riemannSum₂ (fun h => if h = g then 1 else 0) x = x.coeff g := by simp +contextual [riemannSum₂]
    ext g; rw [← this, h, this]
  let st (U : OpenSubgroup G) : (G ⧸ U.toSubgroup → ℤ) →+ C(G, ℤ_[p]) := .mk' (fun c => ⟨fun g => c g,
    have := QuotientGroup.discreteTopology U.isOpen
    (continuous_of_discreteTopology (f := fun g => (c g : ℤ_[p]))).comp QuotientGroup.continuous_mk⟩) fun _ _ => by ext; simp
  have (U : OpenSubgroup G) : ∃ y : Level R U, ∀ c, riemannSum₂ c y = φ (st U c) := by
    have := Fintype.ofFinite (G ⧸ U.toSubgroup)
    let ψ := (φ.comp (st U)).toIntLinearMap
    refine ⟨∑ g, .single g (ψ fun j => if g = j then 1 else 0), fun c => .trans ?_ (ψ.pi_apply_eq_sum_univ c).symm⟩
    simp [mul_comm]
  choose y hy using this
  refine ⟨Iwasawa.mk y fun U V le => ex fun c => ?_, fun f => eq_of_forall_map_eq_mod_pow p fun n B _ q hq => ?_⟩
  · rw [hy]
    refine .trans ?_ (hy U (c ∘ QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) le))
    induction y U using Level.induction with
    | single g a => rw [transition_single, riemannSum_single, riemannSum_single]; rfl
    | add x y a b => simp only [map_add, a, b]
  obtain ⟨U, c, h⟩ := (eventually_exists_approximatesModPow f.continuous n).exists
  rw [h.map_measureIntegral_eq_riemannSum f.continuous q hq, proj_mk, hy, ← sub_eq_zero, ← map_sub, ← map_sub]
  choose w hw using h
  have cw : Continuous w := ((continuous_const_mul ((p : ℤ_[p]) ^ n)).isClosedEmbedding
    (mul_right_injective₀ (NeZero.ne _))).isEmbedding.continuous_iff.2 ((f - st U c).continuous.congr hw)
  rw [show f - st U c = p ^ n • ⟨w, cw⟩ from ContinuousMap.ext fun g => (hw g).trans (by simp), map_nsmul]
  simp [hq]

end ArtinAllFields.CyclicPatchedModules.LocalRingTheory
