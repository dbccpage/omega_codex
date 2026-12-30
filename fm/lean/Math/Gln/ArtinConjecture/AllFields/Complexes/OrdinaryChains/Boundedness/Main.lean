import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Boundedness.Fibres
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Boundedness.Flags
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Cx.Bd
open Ch Sys BorelIwasawa Lc
variable {p N : ℕ} [Fact p.Prime] {K R W Γ : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (X : Side p K)
  {S : Set (Pl K)} {A : Set (Pos K)} {v : Pl K} {δ : Fin N → (Af K)ˣ →* Rˣ} {n : ℤ} [Group Γ]

theorem eq_one_of_pow (odd : p ≠ 2) {u : ℤ_[p]} {k : ℕ} (h : u ^ p ^ k = 1) : u = 1 := by
  induction k generalizing u with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', pow_mul] at h
    replace h := ih h
    obtain ⟨b, hb⟩ : (p : ℤ_[p]) ∣ u - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.sub_mem_ker_iff, ← h, map_pow, ZMod.pow_card]
    refine sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul u p).trans (sub_eq_zero.2 h))).resolve_left fun z => ?_)
    have : (p : ℤ_[p]) ^ 2 ∣ p ^ 1 := by simpa [← hb, z] using odd_sq_dvd_geom_sum₂_sub 1 b (Nat.Prime.odd_of_ne_two Fact.out odd)
    exact absurd ((pow_dvd_pow_iff PadicInt.prime_p.1 PadicInt.prime_p.2.1).1 this) (by omega)

theorem eq_one_of_evalGL_emb_eq_one {γ : GeneralLinearOver K N} (h : evG v (X.emb γ) = 1) : γ = 1 := by
  have : (if v ∈ X.P then inverseTranspose₇ γ else γ) = 1 := Units.ext (Matrix.map_injective (algebraMap K (v.adicCompletion K)).injective
    (congrArg Units.val (((evalGL_emb X v γ).symm.trans h).trans (map_one (Matrix.GeneralLinearGroup.map (algebraMap K _))).symm)))
  split_ifs at this
  exacts [by simpa using congrArg inverseTranspose₇ this, this]

theorem evalGL_eq_one_of_isOfFinOrder {b : borel₂ N K} (fin : IsOfFinOrder b) (h : ∀ i, part {v} (tor X b i) = 1) : evG v b.1 = 1 := by
  obtain ⟨m, pos, e⟩ := fin.exists_pow_eq_one
  have one (i) : evU v (dg i b) = 1 := by by_cases u : v ∈ X.P <;> simpa [tor, u] using congrArg (evU v) (h i)
  have pw (k : ℕ) : (evG v b.1).1 ^ k = (evG v (b ^ k).1).1 := by simp
  have dia (k : ℕ) (i) : (evG v (b ^ k).1).1 i i = 1 := show (evU v (dg i (b ^ k))).1 = 1 by simp [one]
  have : IsUnit (∑ k ∈ .range m, (evG v b.1).1 ^ k) := by
    simp only [pw]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular]
    · simp only [Matrix.sum_apply, dia]
      exact IsUnit.prod_univ_iff.2 fun _ => by simpa using (map_ne_zero (algebraMap K (v.adicCompletion K))).2 (Nat.cast_ne_zero.2 pos.ne')
    · exact fun i j l => (Matrix.sum_apply ..).trans (Finset.sum_eq_zero fun k _ => (congrArg (ev v) ((b ^ k).2 l)).trans (map_zero _))
  exact Units.ext (sub_eq_zero.1 (this.mul_right_eq_zero.1 ((geom_sum_mul _ m).trans (by rw [pw, e]; simp))))

theorem allows_move (γ : GeneralLinearOver K N) {F a} (h : X.Allows A (CoordSubspace.move γ F) (X.emb γ * a)) : X.Allows A F a :=
  h.imp (fun e => Submodule.finrank_eq_zero.1 (by rw [← finrank_move γ, e, finrank_bot]))
    (.imp (fun e => Submodule.eq_top_of_finrank_eq (by rw [← finrank_move γ, e, finrank_top])) (X.pos_move γ F a ▸ ·))

theorem allows_mul (hA : X.IsSupp S A) {F a} {b : GA K N} (h : part S b ∈ borel₂ N K) : X.Allows A F (a * b) ↔ X.Allows A F a := by
  have (v : Pl K) (m : v ∈ S) : X.pos F (a * b) v = X.pos F a v := X.pos_tri F a fun i j l => by
    simpa [m, h l] using (congrFun₂ (map_part S v b) i j).symm
  exact or_congr_right (or_congr_right ⟨fun u => hA _ u _ fun v m => by simp [this v m], fun u => hA _ u _ fun v m => by simp [this v m]⟩)

theorem isClosed_alive_of_isSupp (fin : S.Finite) (hA : X.IsSupp S A) (s : List (SubspaceFlagVertex K N)) : IsClosed (X.alive A s) := by
  simp only [Side.alive, Set.setOf_forall]
  exact isClosed_iInter fun F => isClosed_iInter fun _ => X.isClosed_allows fin hA F

theorem fns_res_subtype {I Y : Type} [Group Y] (act : Γ → I → I) (e : Γ →* Y) (𝒮 : Submodule R (Y → W)) (Z) (H : Subgroup Γ) :
    (fns act e 𝒮 Z).res H.subtype = fns (fun γ : H => act γ) (e.comp H.subtype) 𝒮 Z := rfl

theorem sys_res (𝒮 : Submodule R (GA K N → W)) (Δ : Subgroup (GeneralLinearOver K N)) :
    (X.sys 𝒮 A).res Δ.subtype = fns (fun (γ : Δ) (i : SubspaceFlagVertex K N) => γ.1 • i) (X.emb.comp Δ.subtype) 𝒮 (X.alive A) := fns_res_subtype (· • ·) X.emb 𝒮 (X.alive A) Δ

theorem isFns (U) (π : Submodule R (GA K N → W)) (Δ : Subgroup (GeneralLinearOver K N)) :
    IsFunctionSystem (fun (γ : Δ) (i : SubspaceFlagVertex K N) => γ.1 • i) (X.emb.comp Δ.subtype) (coef S U π) (X.alive A) :=
  IsFunctionSystem.res (act := (· • ·)) (e := X.emb) ⟨X.valid_sys, fun _ _ l _ h F u => h F fun i m => u i (l m), fun _ _ _ => inv_mul_mem_support_of_smul X⟩ Δ

theorem exactAt_fns_chains_of_lt {Y : Type} [Group Y] [Finite Γ] {ι : Γ → GeneralLinearOver K N} {j : Γ →* Y} {𝒮 : Submodule R (Y → W)} {Z} {P : Set (CoordSubspace K N)}
    (h : IsFunctionSystem (fun γ (i : SubspaceFlagVertex K N) => ι γ • i) j 𝒮 Z) (q : Y →* Y) (free : ∀ Δ : Subgroup Y, Finite Δ → IsPGroup p Δ → (∀ x ∈ Δ, q x = 1 → x = 1) →
      ∀ ρ : Representation ℤ Δ 𝒮, (∀ x f a, (ρ x f).1 (x * a) = f.1 a) → Vanishes ρ 0) (pg : IsPGroup p Γ) (inj : ∀ γ, q (j γ) = 1 → γ = 1)
    (hZ : ∀ s a, a ∈ Z s ↔ ∀ F, Shares s F → F ∉ P) (st : ∀ γ, ∀ F ∈ P, CoordSubspace.move (ι γ) F ∈ P) (lt : N + 1 < n) :
    ExactAt (fns (fun γ (i : SubspaceFlagVertex K N) => ι γ • i) j 𝒮 Z).Ch n := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation R Γ 𝒮, ∀ x f a, (ρ x f).1 a = f.1 ((j x)⁻¹ * a) :=
    ⟨⟨⟨fun x => ⟨⟨fun f => ⟨fun a => f.1 ((j x)⁻¹ * a), h.valid.sub_act x [] _ f.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by ext; simp⟩,
      fun _ _ => by ext; simp [mul_assoc]⟩, fun _ _ _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : (Y → W) → 𝒮, ∀ f ∈ 𝒮, e f = f := ⟨invFun Subtype.val, fun f m => invFun_eq (f := (Subtype.val : 𝒮 → _)) ⟨⟨f, m⟩, rfl⟩⟩
  refine IsPt.exactAt (ι := ι) (ρ := ρ) (ev := e) (P := P) rfl ⟨h.valid, fun _ => .of_comb fun r a ha b hb => Subtype.ext ?_,
    fun _ w => ⟨w, w.2, Subtype.ext (he _ w.2)⟩,
    fun γ s f m => Subtype.ext ((he _ (h.valid.sub_act γ s f m)).trans (funext fun a => by rw [hρ, he f m]; rfl)), fun s f m => ?_⟩ st (fun H => ?_) lt
  · rw [he _ (add_mem (Submodule.smul_mem _ r ha) hb), Submodule.coe_add, Submodule.coe_smul, he a ha, he b hb]
  · rw [← Submodule.coe_eq_zero, he f m, funext_iff]
    change (∀ a ∈ Z s, f a = 0) ↔ _
    simp only [hZ, Pi.zero_apply]; clear * -; grind
  let k := j.comp H.subtype
  have i : Injective k := ((injective_iff_map_eq_one j).2 fun γ h => inj γ (by rw [h, map_one])).comp H.subtype_injective
  refine acyclic_of _ (k.ofInjective i) fun σ hσ => free _ (.of_surjective _ k.rangeRestrict_surjective) ((pg.to_subgroup H).of_equiv (k.ofInjective i))
    (by rintro _ ⟨γ, rfl⟩ h; exact (congrArg j (inj γ h)).trans j.map_one) σ ((k.ofInjective i).surjective.forall.2 fun γ f a => ?_)
  rw [hσ, MonoidHom.ofInjective_apply]
  simp only [k, MonoidHom.comp_apply, hρ, inv_mul_cancel_left]

theorem eq_one_of_part {γ : GeneralLinearOver K N} (h : part {v} (X.emb γ) = 1) : γ = 1 := by
  refine eq_one_of_evalGL_emb_eq_one X (v := v) ?_
  generalize X.emb γ = x at h
  simpa using congrArg (evG v) h

theorem exists_forbidden (hA : A = ∅ ∨ A = .univ) : ∃ P : Set (CoordSubspace K N), ∀ F a, X.Allows A F a ↔ F ∉ P := by
  obtain rfl | rfl := hA
  exacts [⟨{F | F = ⊥ ∨ F = ⊤}ᶜ, by simp only [Set.notMem_compl_iff]; simp [Side.Allows]⟩, ⟨∅, by simp [Side.Allows]⟩]

theorem forbidden_move {P : Set (CoordSubspace K N)} (hP : ∀ F a, X.Allows A F a ↔ F ∉ P) (γ : GeneralLinearOver K N) (F) : F ∈ P → CoordSubspace.move γ F ∈ P := by
  have := allows_move X γ (A := A) (F := F) (a := 1)
  rwa [hP, hP, not_imp_not] at this

theorem exact_smooth {𝒮 : Submodule R (GA K N → W)} (val : (X.sys 𝒮 A).Valid)
    (free : ∀ Δ : Subgroup (GA K N), Finite Δ → IsPGroup p Δ → (∀ x ∈ Δ, part {v} x = 1 → x = 1) →
      ∀ ρ : Representation ℤ Δ 𝒮, (∀ x f a, (ρ x f).1 (x * a) = f.1 a) → Vanishes ρ 0) (hA : A = ∅ ∨ A = .univ)
    (Δ : Subgroup (GeneralLinearOver K N)) [Finite Δ] (pg : IsPGroup p Δ) (lt : N + 1 < n) : ExactAt ((X.sys 𝒮 A).res Δ.subtype).Ch n := by
  obtain ⟨P, hP⟩ := exists_forbidden (N := N) X hA
  have fn : IsFunctionSystem (fun (γ : Δ) (i : SubspaceFlagVertex K N) => γ.1 • i) (X.emb.comp Δ.subtype) 𝒮 (X.alive A) :=
    IsFunctionSystem.res (act := (· • ·)) (e := X.emb) ⟨val, fun _ _ l _ h F u => h F fun i m => u i (l m), fun _ _ _ => inv_mul_mem_support_of_smul X⟩ Δ
  rw [sys_res]
  refine exactAt_fns_chains_of_lt (P := P) fn (part {v}) free pg (fun γ h => ?_)
    (fun s a => forall₂_congr fun F _ => hP F a) (fun γ => forbidden_move X hP γ.1) lt
  rw [MonoidHom.comp_apply] at h
  exact OneMemClass.coe_eq_one.1 (eq_one_of_part X h)

variable [Algebra ℤ_[p] R]

include X in
theorem eps_eq_one (T : Set (Pl K)) {x} {k : ℕ} (h : x ^ p ^ k = 1) : eps p T R x = 1 := Units.ext (by
  rw [EpsilonCharacter.val_eps, eq_one_of_pow X.odd (u := eps p T ℤ_[p] x) (k := k) (by rw [← Units.val_pow_eq_pow_val, ← map_pow, h]; simp)]; simp)

theorem wt_torsion {t} {k : ℕ} (h : t ^ p ^ k = 1) : (X.wt S δ t)⁻¹ = ∏ i, δ i (part S (t i)) := by
  have (T : Set (Pl K)) (i) : eps p T R (part S (t i)) = 1 := eps_eq_one X T (k := k) (by rw [← map_pow, ← Pi.pow_apply, h]; simp)
  simp [wt_apply, this]

theorem isSheaf_ps : IsSheaf (X.ps W S δ) (standardFlagStabilizer p N S) := by
  refine ⟨fun _ m => ((mem_ps X).1 m).smooth, fun _ m => ((mem_ps X).1 m).cpt, fun U cl sat f m => ?_⟩
  rw [mem_ps] at m ⊢
  exact ⟨fun a h => by by_cases u : a ∈ U <;> simp [sat a h h.2, u, m.eqv], (LocallyConstant.indicator ⟨f, m.lc⟩ cl).2,
    m.cpt.imp fun C u => ⟨u.1, fun a n => u.2 a (Set.indicator_apply_ne_zero.1 n).2⟩⟩

theorem exists_value (h : IsChar p S δ) (a) (w : W) : ∃ f ∈ X.ps W S δ, f a = w := by
  obtain ⟨C, L, -, -, -, ex, ch⟩ := X.exists_chart (N := N) h.lev
  obtain ⟨E, hE⟩ := ch R W δ h
  obtain ⟨⟨l, c⟩, -⟩ := ex 1
  exact ⟨_, coef_left (E.symm (.single l (.const _ w))).2 (l * c * a⁻¹), by rw [inv_mul_cancel_right, ← hE]; simp⟩

theorem exact_ord (h : IsChar p S δ) (hv : v ∈ S) (free : ∀ Δ : Subgroup (Fin N → (Af K)ˣ), Finite Δ → IsPGroup p Δ →
      (∀ t ∈ Δ, (∀ i, part {v} (t i) = 1) → t = 1) → ∀ ρ : Representation ℤ Δ W, (∀ t w, ρ t w = (∏ i, δ i (part S (t.1 i)) : R) • w) → Vanishes ρ 0)
    (hA : X.IsSupp S A) (Δ : Subgroup (GeneralLinearOver K N)) [Finite Δ] (pg : IsPGroup p Δ) (lt : N + 1 < n) : ExactAt ((X.ord S δ A W).res Δ.subtype).Ch n := by
  have fn := isFns (S := S) (A := A) X (cong p K N) (X.principalSeriesAt W S δ) Δ
  have sat (s) : Sat (standardFlagStabilizer p N S) (X.alive A s) := fun a b m => forall₂_congr fun _ _ => allows_mul X hA m.1
  rw [Side.ord, sys_res]
  refine fn.exactAt tower isClosed_stb_coe (isSheaf_ps X) (fun s => ⟨isClosed_alive_of_isSupp X h.lev.finite hA s, sat s⟩) fun a => ?_
  have val := (fn.res _).inter (fibre_stable (e := X.emb.comp Δ.subtype) (B := standardFlagStabilizer p N S) a)
  obtain ⟨β, hβ⟩ : ∃ β : Shapiro.cosetStabilizer₂ (X.emb.comp Δ.subtype) (standardFlagStabilizer p N S) a →* standardFlagStabilizer p N S, ∀ γ, a * β γ = X.emb γ.1.1 * a :=
    ⟨.mk' (fun γ => ⟨_, (Shapiro.mem_fixer _ _).1 γ.2⟩) fun _ _ => Subtype.ext (by simp [mul_assoc]), fun _ => by simp [mul_assoc]⟩
  generalize Shapiro.cosetStabilizer₂ (X.emb.comp Δ.subtype) (standardFlagStabilizer p N S) a = G at *
  refine IsPt.exactAt (ι := fun γ : G => γ.1.1) (ρ := (Representation.ofDistribMulAction R Rˣ W).comp ((chi X S δ).comp β)⁻¹) (ev := (· a))
    (P := {F | ¬ X.Allows A F a}) rfl ⟨val, fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ => exists_value X h a, fun γ _ f m => ?_, fun s f m => ?_⟩
    (fun γ F m u => m (allows_move X γ.1.1 (by rwa [← hβ, allows_mul X hA (β γ).2.1]))) (fun H => ?_) lt
  · have := ((mem_ps X).1 m).eqv a (β γ⁻¹)
    rwa [hβ, Subgroup.coe_inv, Subgroup.coe_inv, map_inv, map_inv, map_inv] at this
  · refine ⟨fun z => or_iff_not_imp_right.2 fun u => z a ⟨fun F sh => by_contra fun k => u ⟨F, k, sh⟩, by simp⟩, fun z x u => ?_⟩
    have al := (sat s a _ u.2).1 (by simpa using u.1)
    simpa [z.resolve_right fun ⟨F, k, sh⟩ => k (al F sh)] using ((mem_ps X).1 m).eqv a ⟨_, u.2⟩
  let b : H →* borel₂ N K := (((part S).comp (standardFlagStabilizer p N S).subtype).codRestrict _ fun h => h.2.1).comp (β.comp H.subtype)
  let j := (tor X).comp b
  have inj (γ) (k : ∀ i, part {v} (j γ i) = 1) : γ = 1 := Subtype.ext (Subtype.ext (Subtype.ext (eq_one_of_evalGL_emb_eq_one X (v := v) (by
    have : evG v (part S (β γ).1) = 1 := evalGL_eq_one_of_isOfFinOrder X (b.isOfFinOrder (isOfFinOrder_of_finite γ)) k
    rw [evalGL_part, if_pos hv] at this
    simpa only [map_mul, this, mul_one, right_eq_mul] using congrArg (evG v) (hβ γ)))))
  have i : Injective j := (injective_iff_map_eq_one j).2 fun γ k => inj γ (by simp [k])
  have pH := (pg.to_subgroup G).to_subgroup H
  refine acyclic_of _ (j.ofInjective i) fun σ hσ => free _ (.of_surjective _ j.rangeRestrict_surjective) (pH.of_equiv (j.ofInjective i))
    (by rintro _ ⟨γ, rfl⟩ k; rw [inj γ k, map_one]) σ ((j.ofInjective i).surjective.forall.2 fun γ w => ?_)
  obtain ⟨k, hk⟩ := pH γ
  rw [hσ, ← Units.coe_prod, MonoidHom.ofInjective_apply, ← wt_torsion X (k := k) (by rw [← map_pow, hk, map_one])]; rfl

end ArtinAllFields.Cx.Bd
