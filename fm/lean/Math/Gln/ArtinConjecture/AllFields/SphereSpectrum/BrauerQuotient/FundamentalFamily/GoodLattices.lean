import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.Main
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.StaircaseDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical Pointwise
open Function MulAction NumberField
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F
open Ch Ch.Fn ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K L G G₀ 𝒜 : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Group G]
  [MulSemiringAction G L] [Group G₀] {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G}

theorem dim_eq (h : IsLayer X T Y S i σ) : dimX L N = p * dimX K N := by
  let _ := i.toAlgebra
  have := X.totallyComplex; have := Y.totallyComplex
  have : IsGaloisGroup (Subgroup.zpowers σ) K L := ⟨h.fixed.faithful, ⟨fun τ x y => by
    change τ • (i x * y) = i x * τ • y
    rw [smul_mul', (h.fixed.range _).1 ⟨x, rfl⟩]⟩, ⟨fun x => (h.fixed.range x).2⟩⟩
  have e := Module.finrank_mul_finrank ℚ K L
  rw [← IsGaloisGroup.card_eq_finrank (Subgroup.zpowers σ) K L, Nat.card_zpowers, h.order, IsTotallyComplex.finrank, IsTotallyComplex.finrank, mul_assoc] at e
  simp only [dimX, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero, ← Nat.eq_of_mul_eq_mul_left two_pos e]
  ring

theorem sum_inv {M : Type} [AddCommGroup M] (h : σ ^ p = 1) (x : G → M) : ∑ j ∈ Finset.range p, x (σ ^ j) = ∑ j ∈ Finset.range p, x (σ⁻¹ ^ j) := by
  have := Finset.sum_range_succ' (fun j => x (σ ^ j)) p
  rw [Finset.sum_range_succ, h, pow_zero, add_left_inj] at this
  rw [this, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j m => congrArg x ?_
  rw [inv_pow, eq_inv_iff_mul_eq_one, ← pow_add, ← h]; congr 1; have := Finset.mem_range.1 m; omega

theorem isTop [MulAction (GeneralLinearOver K N) 𝒜] {A : Type} {α : GeneralLinearOver K N →* Equiv.Perm A} {good f} (h : (tits K N).IsFund (dimX K N - 1) α good f) (ι : 𝒜 → A)
    (o : ∀ γ v, ι (γ • v) = α γ (ι v)) (gd : ∀ v, ι v ∈ good) (nt : ∀ v, IsNeat (stab α [ι v])) : IsTop fun (a : List 𝒜) t => (f (a.map ι) t : ZMod p) := by
  have g (a : List 𝒜) : ∀ x ∈ a.map ι, x ∈ good := List.forall_mem_map.2 fun v _ => gd v
  have m : (fun (a : List 𝒜) t => (f (a.map ι) t : ZMod p)) ∈ fm p N K 𝒜 (dimX K N) := by
    have nil : (fun t => (f [] t : ZMod p)) = 0 := by ext; simp [h.nil]
    refine ⟨nil, fun γ a t => congrArg Int.cast (.trans (congrArg₂ f (by simp [smul_list, o]) rfl) (h.eqv γ _ t)), ?_⟩
    rintro (_ | ⟨v, a⟩)
    · simp only [List.map_nil, nil, zero_mem]
    · exact mem_bch_cast_degree (mem_bch_succ_of_sup_tits (n := dimX K N - 1 + (a.map ι).length) (nt v) (((h.per _ (g (v :: a))).toSup.le (stab_anti (by simp))).mono fun t e => by
        simp only [e, Int.cast_zero])) (by have := symmetricSpace_dim_pos (K := K) (N := N); simp; omega)
  refine ⟨m, familyDifferential_eq_zero_iff.2 fun a => funext fun t => ?_, fun v => isGen (nt v) (h.dual _ (gd v))⟩
  have c := ArtinSoluble.Z.K.cob_mem (s := a) (S := cocompactChains p N K (dimX K N + a.length - 2)) fun b _ _ => mem_bch_cast_degree (m.2.2 b)
  obtain rfl | ne := eq_or_ne t []
  · exact (cocompact_boundary_mem (m.2.2 a)).1.trans c.1.symm
  by_cases b : (tits K N).bd t
  · exact ((cocompact_boundary_mem (m.2.2 a)).2.bd b).trans (c.2.bd b).symm
  refine (congrFun (cocompact_boundary_eq_tits_boundary (m.2.2 a)) t).trans ((((h.per _ (g a)).toSup.lf vt).del_map (Int.castAddHom (ZMod p)) t).trans ?_)
  rw [del_eq ne b, h.closed _ (g a) t ne b, ArtinSoluble.Z.K.cob_map, ArtinSoluble.Z.K.map_cob, ArtinSoluble.Z.K.cob_apply]; rfl

theorem stab_latActG (v : Set (GA K N) × G₀) : stab (latActG G₀ X) [v] = stab X.latAct [v.1] := by
  ext γ; rw [mem_stab₁, mem_stab₁]; exact Prod.ext_iff.trans (and_iff_left rfl)

section
variable [MulAction (GeneralLinearOver L N) 𝒜] (ι : 𝒜 → Set (GA L N) × G) {x : List 𝒜 → Fun p N L} {n : ℕ} {A A' : Fam p N L G}

def res : Fam p N L G →ₗ[ZMod p] List 𝒜 → Fun p N L := LinearMap.funLeft _ _ (List.map ι)

def ex (x : List 𝒜 → Fun p N L) : Fam p N L G := extend (List.map ι) x 0

variable (Y) in
structure IsAll : Prop where
  inj : Injective ι
  smul : ∀ γ v, ι (γ • v) = latActG G Y γ (ι v)
  good : ∀ v, (ι v).1 ∈ Y.good
  all : ∀ a : _ × G, a.1 ∈ Y.good → ∃ v, ι v = a

variable {ι}

theorem res_rho {s : 𝒜 → 𝒜} (hs : ∀ v, ι (s v) = (adelicGeneralLinearMap (gal L σ) '' (ι v).1, σ * (ι v).2)) (r : ℕ) : res ι (famAct (σ ^ r) A) = (pb p N (gal L σ) s ^ r) (res ι A) := by
  induction r with
  | zero => ext a t; exact congrArg₂ A (by simp [-Matrix.GeneralLinearGroup.map_id]) (map_fix.2 (by simp))
  | succ r ih =>
    rw [pow_succ' (pb _ _ _ _), Module.End.mul_apply, ← ih]; ext a t
    exact congrArg₂ A (by simp only [List.map_map, comp_def, hs, pow_succ, gal_mul, adelicGeneralLinearMap_comp, Set.image_image, mul_assoc]) (by simp [pow_succ, gal_mul, vertexEmbeddingMap_comp])

namespace IsAll
variable (I : IsAll Y ι)
include I

theorem ex_map (a) : ex ι x (List.map ι a) = x a := I.inj.list_map.extend_apply _ _ _

theorem res_ex : res ι (ex ι x) = x := funext I.ex_map

theorem list {a : List _} (g : ∀ x ∈ a, Prod.fst x ∈ Y.good) : ∃ b, List.map ι b = a := exists_map fun v m => I.all v (g v m)

theorem ex_off {a : List _} (g : ¬ ∀ x ∈ a, Prod.fst x ∈ Y.good) : ex ι x a = 0 :=
  extend_apply' _ _ _ (by rintro ⟨b, rfl⟩; exact g (List.forall_mem_map.2 fun v _ => I.good v))

theorem eqGood (e : res ι A = res ι A') : EqGood Y A A' := fun a g => by obtain ⟨b, rfl⟩ := I.list g; exact congrFun e b

theorem stab_map (b : List 𝒜) : stab (latActG G Y) (b.map ι) = stab (toPermHom (GeneralLinearOver L N) 𝒜) b := by
  ext γ; simp only [mem_stab, List.forall_mem_map, ← I.smul, I.inj.eq_iff]; rfl

theorem allStabilizersNeat_goodLattices : AllStabilizersNeat N L 𝒜 := fun v => by rw [← stab_one, ← I.stab_map, List.map_singleton, stab_latActG]; exact I.good v

theorem pre (h : x ∈ fm p N L 𝒜 n) {D} (e : n = D + 1) : IsPreFam Y D (ex ι x) where
  nil := (I.ex_map []).trans h.1
  sup a g := by obtain ⟨b, rfl⟩ := I.list g; rw [I.ex_map, I.stab_map, stab_eq, List.length_map]; exact I.allStabilizersNeat_goodLattices.sup h.1 (mem_bch_cast_degree (h.2.2 b))
  eqv γ a t := by
    have e γ (b : List 𝒜) : (b.map ι).map (latActG G Y γ) = (γ • b).map ι := by simp [smul_list, I.smul]
    obtain ⟨b, rfl⟩ | k := em (∃ b, List.map ι b = a)
    · rw [e, I.ex_map, I.ex_map]; exact h.2.1 γ b t
    · rw [ex, extend_apply' _ _ _ k, extend_apply' _ _ (a.map _) fun ⟨b, m⟩ => k ⟨γ⁻¹ • b, by rw [← e, m]; simp⟩]; rfl

theorem res_d (h : x ∈ fm p N L 𝒜 n) : res ι (dFam (ex ι x)) = dF p N L 𝒜 x := by
  ext a t; simp [res, dFam, familyDifferential_apply, I.ex_map, ArtinSoluble.Z.K.cob_map, ArtinSoluble.Z.K.cob_apply, cocompact_boundary_eq_tits_boundary (h.2.2 a)]

end IsAll
end

theorem image_latAct (h : IsGalLev G Y S) (σ : G) (γ : GeneralLinearOver L N) (a) : adelicGeneralLinearMap (gal L σ) '' Y.latAct γ a = Y.latAct (generalLinearEmbeddingMap (gal L σ) γ) (adelicGeneralLinearMap (gal L σ) '' a) :=
  (Set.image_smul_distrib (adelicGeneralLinearMap (gal L σ)) (Y.emb γ) a).trans (by rw [adelicGeneralLinearMap_emb (h.side σ)]; rfl)

theorem image_mul (σ τ : G) (a : Set (GA L N)) : adelicGeneralLinearMap (gal L σ) '' (adelicGeneralLinearMap (gal L τ) '' a) = adelicGeneralLinearMap (gal L (σ * τ)) '' a := by
  simp only [gal_mul, adelicGeneralLinearMap_comp, Set.image_image]

theorem image_one (a : Set (GA L N)) : adelicGeneralLinearMap (gal L (1 : G)) '' a = a := by simp only [gal_one, adelicGeneralLinearMap_id, Set.image_id']

theorem image_good (h : IsGalLev G Y S) (σ : G) {a : Set (GA L N)} (g : a ∈ Y.good) : adelicGeneralLinearMap (gal L σ) '' a ∈ Y.good := by
  refine (congrArg IsNeat (Subgroup.ext fun γ => ?_)).mpr (isNeat_comap_generalLinearEmbeddingMap (gal L σ⁻¹) g)
  have inj : Injective (Set.image (adelicGeneralLinearMap (N := N) (gal L σ⁻¹))) := LeftInverse.injective (g := Set.image (adelicGeneralLinearMap (gal L σ))) fun a => by
    rw [image_mul, mul_inv_cancel, image_one]
  rw [mem_stab₁, ← inj.eq_iff, image_latAct h, image_mul, inv_mul_cancel, image_one]; exact mem_stab₁.symm

theorem exists_stair [MulSemiringAction G₀ K] (h : IsLayer X T Y S i σ) (sm : Smith p N (gal L σ⁻¹)) (lK : Low p N K) (lL : Low p N L) {f f₀}
    (hf : IsEqFund (N := N) (G := G) Y f) (hf₀ : IsEqFund (N := N) (G := G₀) X f₀) : ∃ u A H, u ≠ 0 ∧ IsFundamentalStaircase Y i σ f f₀ u A H := by
  have := X.totallyComplex; have := Y.totallyComplex
  have pos := symmetricSpace_dim_pos (K := K) (N := N)
  obtain ⟨m, dim, o⟩ : ∃ m, dimX K N + m + 1 = dimX L N ∧ m % 2 = 1 := by
    have pr : p.Prime := Fact.out
    obtain ⟨k, hk⟩ := pr.odd_of_ne_two X.odd
    have : dimX L N = 2 * (k * dimX K N) + dimX K N := by rw [dim_eq h, hk]; ring
    have : 0 < k * dimX K N := Nat.mul_pos (by have := pr.two_le; omega) pos
    exact ⟨dimX L N - dimX K N - 1, by omega⟩
  have σp : σ ^ p = 1 := h.order ▸ pow_orderOf_eq_one σ
  let τ : Subgroup.zpowers σ := ⟨σ⁻¹, inv_mem (Subgroup.mem_zpowers σ)⟩
  have l : IsFixedFieldEmbedding p N i (gal L σ⁻¹) := by
    let _ : MulAction G (SubspaceFlagVertex L N) :=
      { smul := fun σ => vertexEmbeddingMap (gal L σ)
        one_smul := fun v => show vertexEmbeddingMap _ v = v by simp
        mul_smul := fun _ _ v => show vertexEmbeddingMap _ v = vertexEmbeddingMap _ (vertexEmbeddingMap _ v) by rw [gal_mul, vertexEmbeddingMap_comp] }
    refine ⟨(smul_iterate (α := SubspaceFlagVertex L N) σ⁻¹ p).trans (funext fun v => by simp [σp]), fun v => (h.fixed.bx v).trans ⟨fun k => k τ, fun k ρ => ?_⟩⟩
    exact (Subgroup.zpowers_le (H := stabilizer G v)).2 (inv_mem_iff.1 k) ρ.2
  obtain ⟨𝒜, _, ι, inj, ov, gd, all⟩ := exists_sub Y.latAct (Y.good (N := N)) fun γ a g => hf.fund.good_act γ (a, 1) g
  choose s hs using fun v => all _ (image_good h.up σ⁻¹ (gd v))
  have A : IsSet p N (gal L σ⁻¹) s := by
    refine ⟨fun v => (congrArg IsNeat (Subgroup.ext fun γ => by rw [mem_stab₁, ← ov, inj.eq_iff]; rfl)).mp (gd v),
      fun γ v => inj (by rw [hs, ov, ov, hs, image_latAct h.up]), funext fun v => inj ?_⟩
    have (r : ℕ) : ι (s^[r] v) = adelicGeneralLinearMap (gal L (σ⁻¹ ^ r)) '' ι v := by
      induction r with
      | zero => rw [pow_zero, image_one]; rfl
      | succ r ih => rw [iterate_succ_apply', hs, ih, image_mul, pow_succ']
    rw [this, inv_pow, σp, inv_one, image_one]; rfl
  let _ : MulAction (GeneralLinearOver L N) G := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let ι' (v : 𝒜 × G) := (ι v.1, v.2)
  have I : IsAll Y ι' := ⟨inj.prodMap injective_id, fun γ v => Prod.ext (ov _ _) rfl, fun v => gd _, fun a g => (all _ g).elim fun v e => ⟨(v, a.2), Prod.ext e rfl⟩⟩
  let s' : 𝒜 × G → 𝒜 × G := Prod.map s (σ⁻¹ * ·)
  have hs' v : ι' (s' v) = (adelicGeneralLinearMap (gal L σ⁻¹) '' (ι' v).1, σ⁻¹ * (ι' v).2) := Prod.ext (hs _) rfl
  have A' : IsSet p N (gal L σ⁻¹) s' := ⟨I.allStabilizersNeat_goodLattices, fun γ v => Prod.ext (A.smul _ _) rfl, by ext <;> simp [s', A.pow, σp]⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : GA K N → Set (GA L N), ∀ a, cs a = adelicGeneralLinearMap i a • (cong p L N : Set (GA L N)) := ⟨_, fun _ => rfl⟩
  have mv γ a : Y.latAct (generalLinearEmbeddingMap i γ) (cs a) = cs (X.emb γ * a) := by rw [hcs, hcs, map_mul, mul_smul, adelicGeneralLinearMap_emb h.side]; rfl
  have pre a : adelicGeneralLinearMap i ⁻¹' cs a = a • (cong p K N : Set (GA K N)) := by
    ext b; rw [hcs, Set.mem_preimage, mem_leftCoset_iff, mem_leftCoset_iff, ← map_inv, ← map_mul]; exact adelicGeneralLinearMap_mem_cong i
  obtain ⟨ℬ, _, e, ie, oe, ge, ae⟩ := exists_sub ((toPermHom (GeneralLinearOver L N) 𝒜).comp (generalLinearEmbeddingMap i)) {v | ∃ a, ι v = cs a} fun γ v ⟨a, k⟩ =>
    ⟨_, (ov _ _).trans (k ▸ mv γ a)⟩
  choose pt hpt using ge
  have E : IsEmb N i s e := ⟨ie, oe, fun v => inj (by
    have le (σ : G) : adelicGeneralLinearMap (gal L σ) '' (cong p L N : Set (GA L N)) ⊆ cong p L N := Set.image_subset_iff.2 fun _ => (adelicGeneralLinearMap_mem_cong _).2
    rw [hs, hpt, hcs, Set.image_smul_distrib, show adelicGeneralLinearMap (gal L σ⁻¹) (adelicGeneralLinearMap i (pt v)) = _ from (h.fixed.ga _).1 ⟨_, rfl⟩ τ,
      (le σ⁻¹).antisymm (.trans (by rw [image_mul, inv_mul_cancel, image_one]) (Set.image_mono (le σ)))])⟩
  have t₀ := isTop (p := p) hf₀.fund (fun v => (adelicGeneralLinearMap i ⁻¹' ι (e v), 1)) (fun γ v => by rw [E.smul, ov, hpt, mv, pre, pre, mul_smul]; rfl)
  have g₀ v : adelicGeneralLinearMap i ⁻¹' ι (e v) ∈ X.good := by rw [hpt, pre]; exact X.coset_good isLv_congruence_group.isOpen le_rfl _
  have hπ : Over (.id L) N (Prod.fst : 𝒜 × G → 𝒜) := fun _ _ => rfl
  obtain ⟨v₁, k⟩ := all (cs 1) (hcs 1 ▸ Y.coset_good isLv_congruence_group.isOpen le_rfl _)
  obtain ⟨u, ne, B, st, ld, H, hH, kH, top⟩ := A.main l A' sm lK lL dim o (κ := (·, 1)) hπ (fun _ _ => rfl) rfl rfl
    (isTop hf.fund ι' I.smul I.good fun v => by rw [stab_latActG]; exact I.good v)
    (funext₂ fun a t => congrArg Int.cast (.trans (congrArg₂ f (by simp only [List.map_map, comp_def, hs']) rfl) (hf.gal σ⁻¹ _ t))) E
    (ae v₁ ⟨1, k⟩).choose (t₀ g₀ fun v => by rw [stab_latActG]; exact g₀ v)
  obtain ⟨C, C0, C1⟩ : ∃ C : ℕ → _, C 0 = dF p N L 𝒜 (B 0) ∧ ∀ r, C (r + 1) = B r := ⟨fun r => r.casesOn (dF p N L 𝒜 (B 0)) B, rfl, fun _ => rfl⟩
  have mem r : pb p N (.id L) Prod.fst (C r) ∈ fm p N L (𝒜 × G) (dimX K N + r) :=
    familyPullback_mem hπ (by cases r; exacts [C0 ▸ familyDifferential_mem (st.mem 0), C1 _ ▸ st.mem _])
  have re := rho_re (p := p) (N := N) (g := gal L σ⁻¹) (π := Prod.fst) (s' := s') (s := s) rfl
  have inv {x} (k : rho (pb p N (gal L σ⁻¹) s') 0 x = 0) : EqGood Y (famAct σ (ex ι' x)) (ex ι' x) := I.eqGood (by
    rw [show σ = σ⁻¹ ^ (p - 1) by rw [inv_pow, eq_inv_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (NeZero.pos p), σp], res_rho hs', I.res_ex,
      Module.End.pow_apply, iterate_fixed (rho_zero.1 k)])
  have al n x : res ι' (alt p n fun j => famAct (σ⁻¹ ^ j) (ex ι' x)) = rho (pb p N (gal L σ⁻¹) s') n x := by
    simp only [map_alt, res_rho hs', I.res_ex, rho_apply]
  refine ⟨u, fun r => ex ι' (pb p N (.id L) Prod.fst (C r)), ex ι' H, ne, {
    preA := fun r => I.pre (mem r) (by omega)
    preH := I.pre hH rfl
    strict := fun r a => ?_
    invA := inv (by rw [re, C0, st.inv, map_zero])
    invH := inv kH
    zero := I.eqGood (by rw [I.res_d (mem 0), familyDifferential_reindex, C0, familyDifferential_familyDifferential (st.mem 0)]; rfl)
    one := I.eqGood (by rw [I.res_d (mem 1), I.res_ex, familyDifferential_reindex, C0, C1])
    step := fun r le => I.eqGood (by rw [I.res_d (mem _), al, re, familyDifferential_reindex, C1, C1, st.step r (by omega)])
    top := I.eqGood (top.trans ?_)
    lead := fun x t => ?_ }⟩
  · by_cases g : ∀ x ∈ a, x.1 ∈ Y.good
    · obtain ⟨b, rfl⟩ := I.list g
      rw [show (b.map ι').map (·.1, (1 : G)) = (b.map (·.1, 1)).map ι' by simp only [List.map_map]; rfl, I.ex_map, I.ex_map, familyPullback_apply, List.map_map]; rfl
    · rw [I.ex_off g, I.ex_off (by rwa [List.forall_mem_map])]
  · rw [map_add, I.res_d hH, sum_inv σp (famAct · _), ← re, ← al, show dimX L N - dimX K N = m + 1 by omega, C1, alt, if_neg (Nat.not_even_iff.2 o)]
  · choose v hv using fun a => all (cs a) (hcs a ▸ Y.coset_good isLv_congruence_group.isOpen le_rfl _)
    choose w hw using fun a => ae (v a) ⟨a, hv a⟩
    have := congrFun₂ ld (x.map w) t
    simp only [familyPullback_apply, chainRestriction_apply, Pi.smul_apply, List.map_map, comp_def, hw, hv, pre, smul_eq_mul] at this
    rw [← this, show x.map _ = (x.map fun a => (v a, 1)).map ι' by simp only [List.map_map, comp_def, ι', hv, hcs], I.ex_map, familyPullback_apply, chainRestriction_id, List.map_map, C0]; rfl

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F
