import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory
variable {R : Rest} {F K : TotallyRealSubfield}

def plQ (K : TotallyRealSubfield) (Q : Ideal Zb) (hQ : Q.IsMaximal) : TotallyRealFieldFinitePlace K := (ptP K.K K.fd Q hQ).v
def Th (φ : (world R).Fam K) (t : ℂˣ) (Q : Ideal Zb) (g : G) : ℂ :=
  if hQ : Q.IsMaximal then Z (pt K (plQ K Q hQ)) (φ (.inl (plQ K Q hQ))) t
    ((mv (pt K (plQ K Q hQ)) (ptP K.K K.fd Q hQ))⁻¹ * g * mv (pt K (plQ K Q hQ)) (ptP K.K K.fd Q hQ)) else 0
lemma max_smul (u : G) {Q : Ideal Zb} (hQ : Q.IsMaximal) : (u • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _
lemma exists_pt (K : TotallyRealSubfield) {Q : Ideal Zb} (hQ : Q.IsMaximal) : ∃ w, ∃ u ∈ CharactersWithLocalConditions.Gal K.K, Q = u • (pt K w).P :=
  have := (pt K (plQ K Q hQ)).max
  ⟨plQ K Q hQ, trans_primes K.K _ _ (pt K (plQ K Q hQ)).ov⟩
lemma pt_inj {w w' : TotallyRealFieldFinitePlace K} {u} (hu : u ∈ CharactersWithLocalConditions.Gal K.K) (e : (pt K w').P = u • (pt K w).P) : w = w' :=
  IsDedekindDomain.HeightOneSpectrum.ext
    ((pt K w).ov.symm.trans ((Same.under ⟨u, hu, e⟩).trans (pt K w').ov))
lemma sum_above_fin (h : F ≤ K) (v : TotallyRealFieldFinitePlace F) [Fintype {w : TotallyRealFieldFinitePlace K // finitePlaceBelow h w = v}] {M : Type} [AddCommMonoid M]
    (f : SymmetricPowerDeduction.Pl K → M) : ∑ w ∈ above h (.inl v), f w = ∑ w : {w : TotallyRealFieldFinitePlace K // finitePlaceBelow h w = v}, f (.inl w) := by
  symm
  refine Finset.sum_bij (fun w _ => .inl w.1) (fun w _ => ?_) (fun _ _ _ _ e => Subtype.ext (Sum.inl.inj e))
    (fun w hw => ?_) fun _ _ => rfl
  · simp [above, below, w.2]
  · rcases w with w | w
    · exact ⟨⟨w, by simpa [above, below] using hw⟩, Finset.mem_univ _, rfl⟩
    · simp [above, below] at hw
lemma fin_above (h : F ≤ K) (v : TotallyRealFieldFinitePlace F) : Finite {w : TotallyRealFieldFinitePlace K // finitePlaceBelow h w = v} :=
  ((below_finite h (.inl v)).preimage (f := Sum.inl) Sum.inl_injective.injOn).subset
    (t := {w | finitePlaceBelow h w = v}) fun w hw => congrArg Sum.inl hw
lemma reps_gal (F K : TotallyRealSubfield) : ∃ (T : Type) (_ : Fintype T) (r : T → G), Reps (CharactersWithLocalConditions.Gal F.K) (CharactersWithLocalConditions.Gal K.K) r :=
  have := gal_fi K.fd; exists_reps _ _ inferInstance
lemma rk_rel (h : F ≤ K) : (CharactersWithLocalConditions.Gal K.K).relIndex (CharactersWithLocalConditions.Gal F.K) = rk F K := by
  have := Subgroup.relIndex_mul_index (Gal_anti (show F.K ≤ K.K from h))
  rw [gal_index, gal_index] at this
  rw [rk, ← this, Nat.mul_div_cancel _ Module.finrank_pos]
lemma reps_disj {F' K' : TotallyRealSubfield} (h : F ≤ K) (hF : F ≤ F') (hK : K ≤ K') (h' : F' ≤ K') (e : K'.K = K.K ⊔ F'.K)
    (hr : rk K K' = rk F F') {T : Type} [Fintype T] {r : T → G} (H : Reps (CharactersWithLocalConditions.Gal F'.K) (CharactersWithLocalConditions.Gal K'.K) r) :
    Reps (CharactersWithLocalConditions.Gal F.K) (CharactersWithLocalConditions.Gal K.K) r := by
  have inj : ∀ t t', (r t)⁻¹ * r t' ∈ CharactersWithLocalConditions.Gal K.K → t = t' := fun t t' x => H.inj _ _ (by
    rw [e, mem_Gal_sup]; exact ⟨x, mul_mem (inv_mem (H.mem t)) (H.mem t')⟩)
  refine ⟨fun t => Gal_anti hF (H.mem t), fun s hs => ?_, inj⟩
  have := gal_fi K.fd
  let j : T → CharactersWithLocalConditions.Gal F.K ⧸ (CharactersWithLocalConditions.Gal K.K).subgroupOf (CharactersWithLocalConditions.Gal F.K) := fun t =>
    ((⟨r t, Gal_anti hF (H.mem t)⟩ : CharactersWithLocalConditions.Gal F.K) : _ ⧸ _)
  have c1 := Subgroup.relIndex_mul_relIndex _ _ _ (Gal_anti (show K.K ≤ K'.K from hK)) (Gal_anti h)
  have c2 := Subgroup.relIndex_mul_relIndex _ _ _ (Gal_anti (show F'.K ≤ K'.K from h')) (Gal_anti hF)
  have c3 : (CharactersWithLocalConditions.Gal F'.K).relIndex (CharactersWithLocalConditions.Gal F.K) ≠ 0 :=
    have := gal_fi F'.fd; Subgroup.FiniteIndex.index_ne_zero
  rw [rk_rel hK, hr, ← rk_rel hF, ← c2, mul_comm] at c1
  have := (Nat.bijective_iff_injective_and_card j).2 ⟨fun a b x => inj a b (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 x)), by
    rw [Nat.card_eq_fintype_card, H.card]; exact (mul_right_cancel₀ c3 c1).symm⟩
  obtain ⟨t, ht⟩ := this.2 ((⟨s, hs⟩ : CharactersWithLocalConditions.Gal F.K) : _ ⧸ _)
  exact ⟨t, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 ht)⟩

variable (hW : T.Weil)
include hW
lemma Th_eq (φ : (world R).Fam K) (t) {Q w u} (hu : u ∈ CharactersWithLocalConditions.Gal K.K) (e : Q = u • (pt K w).P) (g) :
    Th φ t Q g = Z (pt K w) (φ (.inl w)) t (u⁻¹ * g * u) := by
  have hQ : Q.IsMaximal := e ▸ max_smul u (pt K w).max
  obtain ⟨h1, h2⟩ := hW.mv (pt K (plQ K Q hQ)) (ptP K.K K.fd Q hQ) le_rfl rfl
  rw [Th, dif_pos hQ]
  generalize mv _ _ = m at h1 h2
  have h2 : Q = m • (pt K (plQ K Q hQ)).P := h2
  generalize plQ K Q hQ = w' at h1 h2
  have h3 : (pt K w').P = (m⁻¹ * u) • (pt K w).P := by rw [mul_smul, ← e, h2, inv_smul_smul]
  obtain rfl := pt_inj (mul_mem (inv_mem h1) hu) h3
  rw [← Z_cls hW _ t (d := m⁻¹ * u) ⟨mem_Dec.2 h3.symm, (CharactersWithLocalConditions.Gal K.K).mul_mem (inv_mem h1) hu⟩]
  simp [mul_assoc]
lemma Th_self (φ : (world R).Fam K) (t w g) : Z (pt K w) (φ (.inl w)) t g = Th φ t (pt K w).P g := by
  rw [Th_eq hW φ t (one_mem _) (one_smul _ _).symm]; simp
lemma Th_conj (φ : (world R).Fam K) (t) {Q} (hQ : Q.IsMaximal) {u} (hu : u ∈ CharactersWithLocalConditions.Gal K.K) (g) :
    Th φ t (u⁻¹ • Q) (u⁻¹ * g * u) = Th φ t Q g := by
  obtain ⟨w, m, hm, e⟩ := exists_pt K hQ
  rw [Th_eq hW φ t hm e, Th_eq hW φ t (mul_mem (inv_mem hu) hm) (by rw [mul_smul, ← e])]
  simp [mul_assoc]
lemma Th_not (φ : (world R).Fam K) (t) {Q} (hQ : Q.IsMaximal) {g} (hg : g ∉ CharactersWithLocalConditions.Gal K.K) : Th φ t Q g = 0 := by
  obtain ⟨w, m, hm, e⟩ := exists_pt K hQ
  rw [Th_eq hW φ t hm e, Z_not _ _ _ fun x => hg ?_]
  have := mul_mem (mul_mem hm ((hW.le _).2 x).2) (inv_mem hm)
  simpa [mul_assoc] using this
lemma Th_res (h : F ≤ K) (φ : (world R).Fam F) (t) {Q} (hQ : Q.IsMaximal) (g) :
    Th (RestrictFamily h φ) t Q g = if g ∈ CharactersWithLocalConditions.Gal K.K then Th φ t Q g else 0 := by
  split_ifs with hg
  swap; · exact Th_not hW _ t hQ hg
  obtain ⟨w, m, hm, e⟩ := exists_pt K hQ
  have o := liesOver_point_below hW h w
  rw [Th_eq hW _ t hm e, Th_eq hW φ t (mul_mem (Gal_anti h hm) o.mem) (by rw [mul_smul, ← o.eq, e])]
  refine (Z_res hW o ..).trans ?_
  by_cases x : m⁻¹ * g * m ∈ (pt K w).W
  · rw [restrictConjCharacter_of_mem x]; simp [mul_assoc]
  · rw [restrictConjCharacter_of_not_mem x, Z_not _ _ _ fun y => x ?_]
    rw [o.eqW hW]
    exact ⟨(o.memW hW).2 (by simpa [mul_assoc] using y), (CharactersWithLocalConditions.Gal K.K).mul_mem (mul_mem (inv_mem hm) hg) hm⟩
lemma invariant_induction_eq_sum_transportedInvariant (h : F ≤ K) (φ : (world R).Fam K) (t) (v : TotallyRealFieldFinitePlace F) {T : Type} [Fintype T] {r : T → G}
    (H : Reps (CharactersWithLocalConditions.Gal F.K) (CharactersWithLocalConditions.Gal K.K) r) (g) : Z (pt F v) (InduceFamily h φ (.inl v)) t g =
      ∑ τ, Th φ t ((r τ)⁻¹ • (pt F v).P) ((r τ)⁻¹ * g * r τ) := by
  have := fin_above h v
  have := Fintype.ofFinite {w : TotallyRealFieldFinitePlace K // finitePlaceBelow h w = v}
  have o : ∀ w : {w : TotallyRealFieldFinitePlace K // finitePlaceBelow h w = v}, Ov (pt F v) (pt K w) (mv (pt F v) (pt K w)) := by
    rintro ⟨w, rfl⟩; exact liesOver_point_below hW h w
  choose S i ρ hρ using fun w => (o w).reps hW
  have hD : ∀ w τ, ρ w τ • (pt K w.1).P = (pt K w.1).P := fun w τ =>
    mem_Dec.1 ((hW.le (o w).mid).2 ((hρ w).mem τ)).1
  have e1 : ∀ (w : {w : TotallyRealFieldFinitePlace K // finitePlaceBelow h w = v}) τ, (pt K w.1).P = ((mv (pt F v) (pt K w))⁻¹ * ρ w τ)⁻¹ • (pt F v).P := fun w τ => by
    rw [mul_inv_rev, inv_inv, mul_smul, ← (o w).eq, eq_inv_smul_iff, hD]
  have H' : Reps (CharactersWithLocalConditions.Gal F.K) (CharactersWithLocalConditions.Gal K.K) fun p : Σ w, S w => (mv (pt F v) (pt K p.1))⁻¹ * ρ p.1 p.2 := by
    refine ⟨fun p => (CharactersWithLocalConditions.Gal F.K).mul_mem (inv_mem (o p.1).mem) ((hW.le (o p.1).mid).2 ((hρ p.1).mem _)).2,
      fun γ hγ => ?_, ?_⟩
    · obtain ⟨w, u, hu, e⟩ := exists_pt K (max_smul γ⁻¹ (pt F v).max)
      have hw : finitePlaceBelow h w = v := IsDedekindDomain.HeightOneSpectrum.ext
        ((under_below h w (pt K w).ov).symm.trans ((Same.under ⟨γ * u, mul_mem hγ (Gal_anti h hu), by
          rw [mul_smul, ← e, smul_inv_smul]⟩).trans (pt F v).ov))
      have o' := o ⟨w, hw⟩
      obtain ⟨ω, h1, h2⟩ := hW.dense o'.mid K.K K.fd (mv (pt F v) (pt K w) * γ * u)
        ⟨mem_Dec.2 (by
          show _ • (pt K w).P = (pt K w).P
          rw [mul_smul, ← e, mul_smul, smul_inv_smul]; exact o'.eq.symm),
        (CharactersWithLocalConditions.Gal F.K).mul_mem (mul_mem o'.mem hγ) (Gal_anti h hu)⟩
      obtain ⟨τ, hτ⟩ := (hρ ⟨w, hw⟩).ex ω h1
      refine ⟨⟨⟨w, hw⟩, τ⟩, ?_⟩
      have := (CharactersWithLocalConditions.Gal K.K).mul_mem ((CharactersWithLocalConditions.Gal K.K).mul_mem ((hW.le _).2 hτ).2 h2) (inv_mem hu)
      simpa [mul_assoc] using this
    · rintro ⟨w, τ⟩ ⟨w', τ'⟩ x
      obtain rfl : w' = w := Subtype.ext (pt_inj x (by
        rw [mul_smul, eq_comm, ← eq_inv_smul_iff, inv_inv, e1 w' τ', smul_inv_smul, e1 w τ, smul_inv_smul]))
      congr 1
      refine (hρ w').inj _ _ ?_
      rw [(o w').eqW hW]
      exact ⟨Subgroup.mul_mem _ (inv_mem ((hρ w').mem _)) ((hρ w').mem _), show _ ∈ CharactersWithLocalConditions.Gal K.K by simpa [mul_assoc] using x⟩
  rw [H.sum_eq H' (fun s => Th φ t (s⁻¹ • (pt F v).P) (s⁻¹ * g * s)) fun s _ u _ hu => by
    rw [← Th_conj hW φ t (max_smul s⁻¹ (pt F v).max) hu]; simp [mul_assoc, mul_smul],
    Fintype.sum_sigma, InduceFamily, sum_above_fin, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => (Z_ind hW (o w) (hρ w) ..).trans ?_
  exact Finset.sum_congr rfl fun τ _ => by rw [← e1, ← Th_self hW]
lemma Th_ind (h : F ≤ K) (φ : (world R).Fam K) (t) {Q} (hQ : Q.IsMaximal) {T : Type} [Fintype T] {r : T → G}
    (H : Reps (CharactersWithLocalConditions.Gal F.K) (CharactersWithLocalConditions.Gal K.K) r) (g) :
    Th (InduceFamily h φ) t Q g = ∑ τ, Th φ t ((r τ)⁻¹ • Q) ((r τ)⁻¹ * g * r τ) := by
  obtain ⟨w, m, hm, e⟩ := exists_pt F hQ
  rw [Th_eq hW _ t hm e, invariant_induction_eq_sum_transportedInvariant hW h φ t w (H.mul_left (inv_mem hm)), e]
  simp [mul_assoc, mul_smul]
lemma mackey_fin {F' K' : TotallyRealSubfield} (h : F ≤ K) (hF : F ≤ F') (hK : K ≤ K') (h' : F' ≤ K') (e : K'.K = K.K ⊔ F'.K)
    (hr : rk K K' = rk F F') (φ : (world R).Fam K) (v : TotallyRealFieldFinitePlace F') :
    RestrictFamily hF (InduceFamily h φ) (.inl v) = InduceFamily h' (RestrictFamily hK φ) (.inl v) := Z_inj hW (pt F' v) (by
  funext t g
  obtain ⟨T, _, r, H⟩ := reps_gal F' K'
  have hQ := (pt F' v).max
  rw [Th_self hW, Th_self hW, Th_res hW _ _ _ hQ, Th_ind hW _ _ _ hQ H,
    Th_ind hW _ _ _ hQ (reps_disj h hF hK h' e hr H)]
  simp only [Th_res hW _ _ _ (max_smul _ hQ), e, mem_Gal_sup, Subgroup.mul_mem_cancel_right _ (H.mem _),
    Subgroup.mul_mem_cancel_left _ (inv_mem (H.mem _))]
  split_ifs with hg
  · refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with x
    · rfl
    · exact Th_not hW _ _ (max_smul _ hQ) fun y => x ⟨y, hg⟩
  · simp [hg])
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData NumberField
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory
variable {R : Rest} {F K : TotallyRealSubfield}

lemma emb_rel (φ ψ : Qb →+* ℂ) : ∃ g : G, ∀ x, φ (g x) = ψ x := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => by simp
  let ψ' : Qb →ₐ[ℚ] ℂ := ψ.toRatAlgHom
  exact ⟨ψ'.restrictNormal' Qb, fun x => ψ'.restrictNormal_commutes Qb x⟩
def twistedEmbedding₃ (φ : Qb →+* ℂ) (g : G) : Qb →+* ℂ := φ.comp (g : Qb →+* Qb)
def plR (φ : Qb →+* ℂ) (K : TotallyRealSubfield) (g : G) : TotallyRealFieldInfinitePlace K := InfinitePlace.mk ((twistedEmbedding₃ φ g).comp (algebraMap K.K Qb))
lemma emb_real (K : TotallyRealSubfield) (ψ : K.K →+* ℂ) : ComplexEmbedding.conjugate ψ = ψ :=
  have := K.tr; InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal (.mk ψ))
lemma infinitePlace_eq_iff_inv_mul_mem_gal {φ : Qb →+* ℂ} {g g' : G} : plR φ K g = plR φ K g' ↔ g⁻¹ * g' ∈ CharactersWithLocalConditions.Gal K.K := by
  rw [plR, plR, InfinitePlace.mk_eq_iff, emb_real, or_self, mem_Gal]
  refine ⟨fun h x hx => ?_, fun h => RingHom.ext fun x => ?_⟩
  · have : g x = g' x := φ.injective (congrArg (fun f => f ⟨x, hx⟩) h)
    rw [AlgEquiv.mul_apply, ← this]; exact g.symm_apply_apply x
  · have := congrArg g (h x x.2)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
    exact congrArg φ this.symm
lemma exists_infinitePlace_eq (φ : Qb →+* ℂ) (v : TotallyRealFieldInfinitePlace K) : ∃ g, plR φ K g = v := by
  obtain ⟨ψ, h⟩ := exists_ext K.K v.embedding
  obtain ⟨g, hg⟩ := emb_rel φ ψ
  exact ⟨g, (congrArg InfinitePlace.mk (RingHom.ext fun x : K.K => (hg x).trans (h x))).trans v.mk_embedding⟩
lemma infinitePlace_comap_incl (h : F ≤ K) (φ g) : (plR φ K g).comap (incl h) = plR φ F g := rfl
lemma sum_above_real (h : F ≤ K) (φ g) {T : Type} [Fintype T] {r : T → G}
    (H : Reps (CharactersWithLocalConditions.Gal F.K) (CharactersWithLocalConditions.Gal K.K) r) {M : Type} [AddCommMonoid M] (f : SymmetricPowerDeduction.Pl K → M) :
    ∑ w ∈ above h (.inr (plR φ F g)), f w = ∑ τ, f (.inr (plR φ K (g * r τ))) := by
  symm
  refine Finset.sum_bij (fun τ _ => .inr (plR φ K (g * r τ))) (fun τ _ => ?_)
    (fun _ _ _ _ e => H.inj _ _ (by simpa [mul_assoc] using infinitePlace_eq_iff_inv_mul_mem_gal.1 (Sum.inr.inj e)))
    (fun w hw => ?_) fun _ _ => rfl
  · simp [above, below, infinitePlace_comap_incl, infinitePlace_eq_iff_inv_mul_mem_gal, H.mem]
  · rcases w with w | w
    · simp [above, below] at hw
    · obtain ⟨g', rfl⟩ := exists_infinitePlace_eq φ w
      obtain ⟨τ, hτ⟩ := H.ex (g⁻¹ * g') (infinitePlace_eq_iff_inv_mul_mem_gal.1 (by simpa [above, below, infinitePlace_comap_incl, eq_comm] using hw))
      exact ⟨τ, Finset.mem_univ _, congrArg _ (infinitePlace_eq_iff_inv_mul_mem_gal.2 (by simpa [mul_assoc] using hτ))⟩
lemma bind_id {α : Type} (φ : Multiset (α × ℝ)) :
    (φ.bind fun a => ({a.1} : Multiset α).map fun c => (c, a.2)) = φ := by
  simpa using (Multiset.bind_singleton φ id).trans (Multiset.map_id _)
lemma restrictParameter_real (h : F ≤ K) (v w) (φ) : restrictParameter (W := world R) h (.inr v) (.inr w) φ = φ := bind_id φ
lemma induceParameter_real (h : F ≤ K) (v w) (φ) : induceParameter (W := world R) h (.inr v) (.inr w) φ = φ := bind_id φ
lemma induction_real_eq_sum (h : F ≤ K) (φ g) {T : Type} [Fintype T] {r : T → G} (H : Reps (CharactersWithLocalConditions.Gal F.K) (CharactersWithLocalConditions.Gal K.K) r)
    (ψ : (world R).Fam K) : InduceFamily h ψ (.inr (plR φ F g)) =
      ∑ τ, show locR.Par from ψ (.inr (plR φ K (g * r τ))) :=
  (sum_above_real h φ g H _).trans (Finset.sum_congr rfl fun _ _ => induceParameter_real h _ _ _)
lemma mackey_real {F' K' : TotallyRealSubfield} (h : F ≤ K) (hF : F ≤ F') (hK : K ≤ K') (h' : F' ≤ K')
    (e : K'.K = K.K ⊔ F'.K) (hr : rk K K' = rk F F') (ψ : (world R).Fam K) (v : TotallyRealFieldInfinitePlace F') :
    RestrictFamily hF (InduceFamily h ψ) (.inr v) = InduceFamily h' (RestrictFamily hK ψ) (.inr v) := by
  obtain ⟨T, _, r, H⟩ := reps_gal F' K'
  obtain ⟨φ, -⟩ := exists_ext F'.K v.embedding
  obtain ⟨g, rfl⟩ := exists_infinitePlace_eq φ v
  refine ((restrictParameter_real hF (plR φ F g) (plR φ F' g) _).trans (induction_real_eq_sum h φ g (reps_disj h hF hK h' e hr H) ψ)).trans
    (Eq.trans ?_ (induction_real_eq_sum h' φ g H _).symm)
  exact Finset.sum_congr rfl fun τ _ => (restrictParameter_real hK (plR φ K (g * r τ)) (plR φ K' (g * r τ)) _).symm

lemma dim_map_pair {l : Loc} (M : Multiset l.Irr) (r : ℝ) : parameterDim (M.map fun c => (c, r)) = (M.map l.dim).sum := by
  simp [parameterDim]

theorem localFacts (hW : T.Weil) (hE : T.EpsLoc) (R : Rest) : SymmetricPowerDeduction.LocalFacts (world R) where
  laws K v := by rcases v with v | v; exacts [laws_fin hW _ hE, laws_real]
  q_eq K v := congrArg Nat.cast (hW.phi (pt K v)).2.2.2
  unr_one K v := ⟨⟨rfl, fun _ hg => trivialIrreducibleWeilCharacter_apply ((hW.le (pt K v)).1 hg)⟩, trivialIrreducibleWeilCharacter_apply (hW.phi (pt K v)).1⟩
  re_one _ _ := rfl
  re_dim _ _ _ := ⟨rfl, rfl⟩
  re_dual _ _ _ := rfl
  real_tensor _ _ _ _ := Multiset.map_id _
  re_L _ _ _ := rfl
  re_res _ _ _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  res_dim h v w e a := by
    subst e; rcases w with w | w
    · have := dim_restrictParameter hW (liesOver_point_below hW h w) {(a, 0)}
      rw [restrictParameter₂, Multiset.singleton_bind, dim_map_pair] at this
      exact this.trans (Multiset.sum_singleton _)
    · exact Multiset.sum_singleton _
  ind_dim h v w e a := by
    subst e; rcases w with w | w
    · have := dim_induceParameter hW (liesOver_point_below hW h w) {(a, 0)}
      rw [induceParameter₂, Multiset.singleton_bind, dim_map_pair] at this
      exact this.trans (congrArg₂ _ (hW.idx h w).2 (Multiset.sum_singleton _))
    · exact (Multiset.sum_singleton _).trans (one_mul _).symm
  restrictTensor h v w e φ ψ := by
    subst e; rcases w with w | w
    · exact resQ_tenP hW (liesOver_point_below hW h w) φ ψ
    · have H := restrictParameter_real (R := R) h (w.comap (incl h)) w
      exact (H _).trans (congrArg₂ (tenP (l := locR)) (H φ) (H ψ)).symm
  res_dual h v w e φ := by
    subst e; rcases w with w | w
    · exact restrictParameter_dual hW (liesOver_point_below hW h w) φ
    · have H := restrictParameter_real (R := R) h (w.comap (incl h)) w
      exact (H _).trans (congrArg (dualP (l := locR)) (H φ)).symm
  ind_dual h v w e φ := by
    subst e; rcases w with w | w
    · exact induceParameter_dual hW (liesOver_point_below hW h w) φ
    · have H := induceParameter_real (R := R) h (w.comap (incl h)) w
      exact (H _).trans (congrArg (dualP (l := locR)) (H φ)).symm
  proj h v w e φ ψ := by
    subst e; rcases w with w | w
    · exact tensor_induceParameter hW (liesOver_point_below hW h w) φ ψ
    · have H := induceParameter_real (R := R) h (w.comap (incl h)) w
      exact (congrArg₂ (tenP (l := locR)) (restrictParameter_real h (w.comap (incl h)) w φ).symm (H ψ)).trans (H _).symm
  mackey h hF hK h' e hr φ := funext fun v => by
    rcases v with v | v
    exacts [mackey_fin hW h hF hK h' e hr φ v, mackey_real h hF hK h' e hr φ v]
  split h v w e hd := by
    subst e; rcases w with w | w
    · exact split0 hW (liesOver_point_below hW h w) ((hW.idx h w).2.trans hd)
    · exact ⟨Equiv.refl _, fun _ => ⟨rfl, rfl, rfl, Iff.rfl⟩⟩
  res_unr h v w e a ha := by subst e; exact restrictIndecomposable_unramified hW (liesOver_point_below hW h w) (relIndex_weilGroup_eq_inertia_mul_fIdx hW h w).2.2.1 a ha
  ind_unr h v w e he := by
    subst e
    obtain ⟨f0, h1, h2, h3⟩ := relIndex_weilGroup_eq_inertia_mul_fIdx hW h w
    exact ⟨h1, f0, induceIndecomposable_unramified hW (liesOver_point_below hW h w) f0 h2 h3 ((hW.idx h w).1.trans he)⟩
  ind_L h v w e φ s := by
    subst e; rcases w with w | w
    · exact ⟨parameterLFactorInv_induceParameter hW (liesOver_point_below hW h w) φ s, hE.ind R h _ w rfl φ s⟩
    · have H := induceParameter_real (R := R) h (w.comap (incl h)) w φ
      refine ⟨congrArg (ParameterLFactorInv (l := locR) · s) H, (congrArg (parameterEpsilon (l := locR) · s) H).trans ?_⟩
      exact ((congrArg (· * _) (one_pow _)).trans (one_mul _)).symm
  lam_prod := hE.lam_prod
end WeilDeligneTheory
end
end
