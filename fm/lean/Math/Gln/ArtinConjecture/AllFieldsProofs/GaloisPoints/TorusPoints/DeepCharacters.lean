import Gln.ArtinConjecture.AllFields.GaloisPoints.Cone
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YTorus1
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal

variable {p : ℕ}

theorem pow_sub_one_mem {B : Type} [CommRing B] {I : Ideal B} (hp : (p : B) ∈ I) {y : B} (h : y - 1 ∈ I) (k : ℕ) :
    y ^ p ^ k - 1 ∈ I ^ (k + 1) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have e := geom_sum_mul (y ^ p ^ k) p
    rw [← pow_mul, ← pow_succ] at e
    rw [← e, pow_succ' I (k + 1)]
    refine Ideal.mul_mem_mul ?_ ih
    have h1 : y ^ p ^ k - 1 ∈ I := Ideal.pow_le_self k.succ_ne_zero ih
    have : ∀ i, (y ^ p ^ k) ^ i - 1 ∈ I := fun i => by
      obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one (y ^ p ^ k) i
      rw [hc]; exact I.mul_mem_right _ h1
    have e2 : ∑ i ∈ Finset.range p, (y ^ p ^ k) ^ i =
        (∑ i ∈ Finset.range p, ((y ^ p ^ k) ^ i - 1)) + (p : B) := by simp [Finset.sum_sub_distrib]
    rw [e2]
    exact add_mem (sum_mem fun i _ => this i) hp

theorem units_eq_one {B : Type} [CommRing B] (I : Ideal B) [IsHausdorff I B] (u : Bˣ)
    (h : ∀ k, (u : B) - 1 ∈ I ^ k) : u = 1 :=
  Units.ext (sub_eq_zero.1 (IsHausdorff.haus (I := I) inferInstance _ fun k => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact h k))

def modKer {G B : Type} [Group G] [CommRing B] (χ : G →* Bˣ) (J : Ideal B) : Subgroup G :=
  ((Units.map (Ideal.Quotient.mk J).toMonoidHom).comp χ).ker

theorem mem_modKer {G B : Type} [Group G] [CommRing B] {χ : G →* Bˣ} {J : Ideal B} {g : G} :
    g ∈ modKer χ J ↔ (χ g : B) - 1 ∈ J := by
  rw [modKer, MonoidHom.mem_ker, Units.ext_iff, ← Ideal.Quotient.eq]
  simp

theorem pow_mem_modKer {G B : Type} [Group G] [CommRing B] {χ : G →* Bˣ} {I : Ideal B} (hp : (p : B) ∈ I)
    (h1 : ∀ x, (χ x : B) - 1 ∈ I) (k : ℕ) (g : G) : g ^ p ^ k ∈ modKer χ (I ^ k) := by
  rw [mem_modKer, map_pow, Units.val_pow_eq_pow_val]
  exact Ideal.pow_le_pow_right k.le_succ (pow_sub_one_mem hp (h1 g) k)

theorem kills_clKer {K : Subgroup (𝔾 p)} {T : Set (Place p)} {B : Type} [CommRing B] (I : Ideal B) [IsHausdorff I B]
    (hp : (p : B) ∈ I) (χ : K →* Bˣ) (h1 : ∀ x, (χ x : B) - 1 ∈ I) (hc : ∀ k, IsOpen (modKer χ (I ^ k) : Set K))
    (unr : ∀ w ∉ T, ∀ x : K, (x : 𝔾 p) ∈ w.I → χ x = 1) {x : K} (hx : x ∈ clKer K T) : χ x = 1 :=
  units_eq_one I _ fun k => mem_modKer.1 <| Subgroup.mem_sInf.1 hx (modKer χ (I ^ k))
    ⟨hc k, Abelianization.commutator_subset_ker _, ⟨k, pow_mem_modKer hp h1 k⟩,
      fun w hw y hy => mem_modKer.2 (by simp [unr w hw y hy])⟩

theorem isOpen_modKer_of_zpFinite {G B : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [IsFiniteZpModule p G] [CommRing B]
    {I : Ideal B} (hp : (p : B) ∈ I) (η : G →* Bˣ) (h1 : ∀ x, (η x : B) - 1 ∈ I) (k : ℕ) :
    IsOpen (modKer η (I ^ k) : Set G) :=
  Subgroup.isOpen_mono (by rintro _ ⟨g, rfl⟩; exact pow_mem_modKer hp h1 k g) (IsFiniteZpModule.isOpen_range_pow G k)

theorem isOpen_modKer_of_isCont {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing B] [IsLocalRing B]
    (χ : G →* Bˣ) (hc : IsCont B fun g => (χ g : B)) (k : ℕ) : IsOpen (modKer χ (maximalIdeal B ^ k) : Set G) := by
  obtain ⟨N, -, -, c⟩ := hc
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [c k 1] with g hg
  rw [SetLike.mem_coe, mem_modKer]
  rw [map_one, Units.val_one, IsLocalRing.ringJacobson_eq_maximalIdeal] at hg
  exact (Submodule.smul_le.2 fun a ha b _ => Ideal.mul_mem_right b _ ha) hg

variable [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem loc_place (S : F.Lev) (v : F.Prime) {g : 𝔾 p} (hg : g ∈ v.D) : S.loc v.place g = S.incl v (cl v.D Set.univ g) := by
  have hd : F.mover v.place ∈ v.D := by
    refine ⟨?_, F.mover_mem _⟩
    have := F.mover_smul v.place
    rw [F.prime_place] at this
    exact this
  rw [Fld.Lev.loc, F.prime_place]
  congr 1
  unfold cl
  rw [dif_pos hg, dif_pos (mul_mem (mul_mem hd hg) (inv_mem hd))]
  have : toCl v.D Set.univ ⟨_, mul_mem (mul_mem hd hg) (inv_mem hd)⟩ =
      toCl v.D Set.univ ⟨_, hd⟩ * toCl v.D Set.univ ⟨g, hg⟩ * (toCl v.D Set.univ ⟨_, hd⟩)⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul]; rfl
  rw [this, mul_comm (toCl v.D Set.univ ⟨_, hd⟩), mul_inv_cancel_right]

theorem proj_incl (S : F.Lev) (v u : S.primes) (a : v.1.H) : S.proj u (S.incl v.1 a) = Pi.mulSingle (M := fun v : S.primes => v.1.H) v a u := by
  show Pi.mulSingle (M := fun v : F.Prime => v.H) v.1 a u.1 = _
  rcases eq_or_ne u v with rfl | h
  · simp
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne fun e => h (Subtype.ext e)]

theorem prod_incl (S : F.Lev) (h : S.H) : h = ∏ v : S.primes, S.incl v.1 (S.proj v h) := by
  have key : ∀ u, S.proj u h = S.proj u (∏ v : S.primes, S.incl v.1 (S.proj v h)) := fun u => ?_
  · exact funext key
  rw [map_prod]
  simp only [proj_incl]
  rw [Fintype.prod_pi_mulSingle]

theorem prod_emb (S : F.Lev) {N : ℕ} (a : S.Tor N) : a = ∏ i, S.emb i (a i) := by
  exact (Finset.univ_prod_mulSingle a).symm

theorem tor_ext (S : F.Lev) {N : ℕ} {M : Type} [CommGroup M] (η η' : S.Tor N →* M)
    (h : ∀ v ∈ S.primes, ∀ g ∈ Dec v, ∀ i, η (S.emb i (S.loc v.place g)) = η' (S.emb i (S.loc v.place g))) : η = η' := by
  refine MonoidHom.ext fun a => ?_
  rw [prod_emb S a, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_incl S (a i), map_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨x, hx⟩ := toCl_surjective _ _ (S.proj v (a i))
  have e : S.incl v.1 (S.proj v (a i)) = S.loc v.1.place (x : 𝔾 p) := by
    rw [loc_place S v.1 x.2, ← hx, cl, dif_pos x.2]
  rw [e]
  exact h v.1 v.2 ⟨x, x.2.2⟩ (Subgroup.mem_subgroupOf.2 x.2.1) i

theorem isClosed_dec (v : F.Prime) : IsClosed (v.D : Set (𝔾 p)) := v.place.isClosed_D.inter F.K.isClosed

theorem open_sub_dec (v : F.Prime) {U : Subgroup v.D} (hU : IsOpen (U : Set v.D)) :
    ∃ M : LimitField p, ∀ x : v.D, (x : 𝔾 p) ∈ M → x ∈ U := by
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 hU
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO (show ((1 : v.D) : 𝔾 p) ∈ O by
    rw [← Set.mem_preimage, e]; exact one_mem U)
  exact ⟨M.toOpenSubgroup, fun x hx => by rw [← SetLike.mem_coe, ← e]; exact hM hx⟩

theorem hom_ext_deep {v : F.Prime} (hd : Deep v) {B : Type} [CommRing B] (I : Ideal B) [IsHausdorff I B] (hp : (p : B) ∈ I)
    (η η' : v.H →* Bˣ) (h1 : ∀ x, (η x : B) - 1 ∈ I) (h1' : ∀ x, (η' x : B) - 1 ∈ I)
    (et : η (cl _ _ (tau v : 𝔾 p)) = η' (cl _ _ (tau v : 𝔾 p))) (ef : η (cl _ _ (frob v : 𝔾 p)) = η' (cl _ _ (frob v : 𝔾 p))) :
    η = η' := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨x, rfl⟩ := toCl_surjective _ _ a
  rw [← div_eq_one]
  refine units_eq_one I _ fun k => ?_
  let χ : v.D →* Bˣ := (η / η').comp (toCl v.D Set.univ).toMonoidHom
  have h2 : ∀ y, ((η / η') y : B) - 1 ∈ I := fun y => by
    have : ((η / η') y : B) - 1 = (((η' y)⁻¹ : Bˣ) : B) * ((η y - 1) - (η' y - 1)) := by
      simp [div_eq_mul_inv, mul_sub]; ring
    rw [this]; exact I.mul_mem_left _ (sub_mem (h1 y) (h1' y))
  have ho : IsOpen (modKer χ (I ^ k) : Set v.D) :=
    (isOpen_modKer_of_zpFinite hp (η / η') h2 k).preimage (toCl v.D Set.univ).continuous
  have hH : IsClosed (((modKer χ (I ^ k)).map v.D.subtype : Subgroup (𝔾 p)) : Set (𝔾 p)) :=
    (isClosed_dec v).isClosedEmbedding_subtypeVal.isClosedMap _ (@Subgroup.isClosed_of_isOpen v.D _ _ _ _ ho)
  have hm := Deep.marked hd
  have mem : ∀ (g : 𝔾 p) (hg : g ∈ v.D), η (cl _ _ g) = η' (cl _ _ g) → g ∈ (modKer χ (I ^ k)).map v.D.subtype := fun g hg e =>
    ⟨⟨g, hg⟩, mem_modKer.2 (by
      rw [cl, dif_pos hg] at e
      simp [χ, e]), rfl⟩
  have hτ : (tau v : 𝔾 p) ∈ v.D := ⟨v.place.I_le_D hm.isTau.1.1, (tau v).2⟩
  have hφ : (frob v : 𝔾 p) ∈ v.D := ⟨hm.isFrob.mem_D, (frob v).2⟩
  obtain ⟨y, hy, e⟩ := hm.toIsOver.D_le hH (mem _ hτ et) (mem _ hφ ef) x.2
  obtain rfl : y = x := Subtype.ext e
  exact mem_modKer.1 hy

theorem exists_coords_cl {v : F.Prime} (hd : Deep v) : ∃ f : v.D →ₜ* Multiplicative (Fin 2 → ℤ_[p]),
    (∀ x : v.D, (x : 𝔾 p) = (tau v : 𝔾 p) → f x = .ofAdd (Pi.single 0 1)) ∧
    (∀ x : v.D, (x : 𝔾 p) = (frob v : 𝔾 p) → f x = .ofAdd (Pi.single 1 1)) ∧ ∀ x, f x = 1 ↔ x ∈ clKer v.D Set.univ := by
  obtain ⟨f, f1, f2, f3⟩ := (Deep.marked hd).exists_coords
  let r : Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative (Fin 2 → ℤ_[p]) :=
    ⟨.mk' (fun t => .ofAdd ![t.toAdd.1, t.toAdd.2]) fun a b => by rw [← ofAdd_add]; congr 1; ext i; fin_cases i <;> simp,
      show Continuous fun t : ℤ_[p] × ℤ_[p] => ![t.1, t.2] from continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop⟩
  refine ⟨r.comp f, fun x e => ?_, fun x e => ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · show r (f x) = _
    rw [f1 x e]
    exact congrArg Multiplicative.ofAdd (funext fun i => by fin_cases i <;> simp)
  · show r (f x) = _
    rw [f2 x e]
    exact congrArg Multiplicative.ofAdd (funext fun i => by fin_cases i <;> simp)
  · have h' : f x = 1 := by
      have := congrArg Multiplicative.toAdd h
      exact congrArg Multiplicative.ofAdd (Prod.ext (congrFun this 0) (congrFun this 1))
    refine Subgroup.mem_sInf.2 fun U hU => ?_
    obtain ⟨m, hm⟩ := hU.2.2.1
    obtain ⟨M, hM⟩ := open_sub_dec v hU.1
    obtain ⟨n, hn, hx⟩ := f3 x h' M
    have hxn : x ^ n ∈ U := hM _ (by simpa using hx)
    obtain ⟨a, c, e⟩ : IsCoprime (n : ℤ) ((p ^ m : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2
      (Nat.Coprime.pow_left m ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hn)).symm
    rw [← zpow_one x, ← e, zpow_add, mul_comm a, mul_comm c, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact mul_mem (zpow_mem hxn a) (zpow_mem (hm x) c)
  · have key : ∀ k, ∃ y, y ^ p ^ k = r (f x) := fun k =>
      clKer_le_comap_open (r.comp f) ⟨(powMonoidHom (p ^ k) : Multiplicative (Fin 2 → ℤ_[p]) →* _).range,
        IsFiniteZpModule.isOpen_range_pow _ k⟩ ⟨k, fun b => ⟨b, rfl⟩⟩ (fun w hw => absurd trivial hw) h
    show r (f x) = 1
    refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
    refine (IsHausdorff.haus (I := maximalIdeal ℤ_[p]) inferInstance _ fun k => ?_ : (Multiplicative.toAdd (r (f x))) i = 0)
    obtain ⟨y, hy⟩ := key k
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← hy, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact ⟨y.toAdd i, by simp⟩

theorem torsionFree_deep {v : F.Prime} (hd : Deep v) (a : v.H) (ha : IsOfFinOrder a) : a = 1 := by
  obtain ⟨x, rfl⟩ := toCl_surjective _ _ a
  obtain ⟨f, -, -, hf⟩ := exists_coords_cl hd
  obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 ha
  rw [← map_pow] at e
  have := (hf (x ^ m)).2 ((QuotientGroup.eq_one_iff (N := clKer v.D Set.univ) _).1 e)
  rw [map_pow] at this
  refine (QuotientGroup.eq_one_iff (N := clKer v.D Set.univ) x).2 ((hf x).1 ?_)
  refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
  have t := congrFun (congrArg Multiplicative.toAdd this) i
  simp only [toAdd_pow, Pi.smul_apply, toAdd_one, Pi.zero_apply] at t
  exact (smul_eq_zero.1 t).resolve_left hm.ne'

theorem exists_deep_char {v : F.Prime} (hd : Deep v) {B : Type} [CommRing B] (J : Ideal B) [IsAdicComplete J B] (hp : (p : B) ∈ J)
    (a c : B) (ha : a - 1 ∈ J) (hc : c - 1 ∈ J) :
    ∃ η : v.H →* Bˣ, (∀ x, (η x : B) - 1 ∈ J) ∧ (η (cl _ _ (tau v : 𝔾 p)) : B) = a ∧ (η (cl _ _ (frob v : 𝔾 p)) : B) = c := by
  obtain ⟨χ, -, h1, hv⟩ := (IsFreeFamily.of_hom (.id (Multiplicative (Fin 2 → ℤ_[p]))) (g := fun i => .ofAdd (Pi.single i 1))
    fun i => rfl).exists_char J hp ![a, c] (fun i => by fin_cases i <;> simpa)
  obtain ⟨f, f1, f2, hf⟩ := exists_coords_cl hd
  let ψ : v.D →* Bˣ := χ.comp f.toMonoidHom
  have hk : clKer v.D Set.univ ≤ ψ.ker := fun x hx => by simp [ψ, MonoidHom.mem_ker, (hf x).2 hx]
  refine ⟨QuotientGroup.lift _ ψ hk, fun x => ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := toCl_surjective _ _ x
    exact h1 _
  · have hτ : (tau v : 𝔾 p) ∈ v.D := ⟨v.place.I_le_D (Deep.marked hd).isTau.1.1, (tau v).2⟩
    rw [cl, dif_pos hτ]
    show (χ (f ⟨_, hτ⟩) : B) = a
    rw [f1 _ rfl, hv 0]; rfl
  · have hφ : (frob v : 𝔾 p) ∈ v.D := ⟨(Deep.marked hd).isFrob.mem_D, (frob v).2⟩
    rw [cl, dif_pos hφ]
    show (χ (f ⟨_, hφ⟩) : B) = c
    rw [f2 _ rfl, hv 1]; rfl

end ArtinAllFieldsProofs.YTorus1
