import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.OrdinaryLifts
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.PadicHodgeTheory

open scoped NumberField Pointwise Matrix TensorProduct Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting

namespace PadicHodge
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j : Qb →+* Qp p} {n d : ℕ} {k k' : Fld}
  {H : Subgroup (Γ p)}

theorem toGL_val' {A : Type} [CommRing A] {M : Matrix (Fin n) (Fin n) A} (h : IsUnit M) :
    (AutomorphicRepresentationsGL.toGL M).val = M := Classical.epsilon_spec (p := fun g : GL (Fin n) A => g.val = M) h

theorem exists_comp (j j' : Qb →+* Qp p) : ∃ s : G, j' = j.comp (s : Qb →+* Qb) := by
  let _ := j.toAlgebra
  exact ⟨j'.toRatAlgHom.restrictNormal' Qb,
    RingHom.ext fun x => (j'.toRatAlgHom.restrictNormal_commutes Qb x).symm⟩

theorem semistable_of_crystalline {ρ : LRep p n} (h : Crys H ρ) : SSt H ρ := by
  obtain ⟨r, W, hW⟩ := h
  have e : ∀ g (t : Qp p ⊗[ℤ_[p]] Bcris p), algClosureTensorMap (σS g) (cst t) = cst (algClosureTensorMap (σB g) t) := fun g t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul c x => exact congrArg (c ⊗ₜ ·) (σS_C g x)
  refine ⟨r, Matrix.GeneralLinearGroup.map (cst (p := p) (R := ℤ_[p]) (B := Bcris p)).toRingHom W,
    fun g hg => ?_⟩
  have := congrArg (fun M => M.map (cst (p := p) (R := ℤ_[p]) (B := Bcris p))) (hW g hg)
  simp only [act, map_alg] at this
  refine Eq.trans ?_ this
  rw [act]; congr 1; ext a b; exact e g _

noncomputable def blk {A : Type} [CommRing A] :
    (Fin d → Matrix (Fin n) (Fin n) A) →+* Matrix (Fin (n * d)) (Fin (n * d)) A :=
  (Matrix.reindexRingEquiv A finProdFinEquiv).toRingHom.comp (Matrix.blockDiagonalRingHom _ _ A)
theorem blk_map {A B : Type} [CommRing A] [CommRing B] (f : A → B) (h : f 0 = 0)
    (M : Fin d → Matrix (Fin n) (Fin n) A) : (blk M).map f = blk fun i => (M i).map f :=
  congrArg (Matrix.reindex _ _) (Matrix.blockDiagonal_map M f h)
theorem blk_mulVec {A : Type} [CommRing A] (M : Fin d → Matrix (Fin n) (Fin n) A) (x) (a i) :
    (blk M *ᵥ x) (finProdFinEquiv (a, i)) = (M i *ᵥ fun b => x (finProdFinEquiv (b, i))) a := by
  have : ∀ q, blk M (finProdFinEquiv (a, i)) (finProdFinEquiv q) = Matrix.blockDiagonal M (a, i) q :=
    fun q => congrArg₂ (Matrix.blockDiagonal M) (finProdFinEquiv.symm_apply_apply _)
      (finProdFinEquiv.symm_apply_apply q)
  simp only [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, this]
  simp [Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
theorem finrank_pi_le {K : Type} [Field K] (V : Fin d → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] : Module.finrank K (∀ i, V i) ≤ ∑ i, Module.finrank K (V i) := by
  by_cases f : Module.Finite K (∀ i, V i)
  · have := fun i => Module.Finite.of_surjective (LinearMap.proj (R := K) (φ := V) i)
      (Function.surjective_eval i)
    exact (Module.finrank_pi_fintype K).le
  · rw [Module.finrank_of_not_finite f]; exact Nat.zero_le _
theorem finrank_blk_le {K T : Type} [Field K] [AddCommGroup T] [Module K T]
    (S : Submodule K (Fin (n * d) → T)) (V : Fin d → Submodule K (Fin n → T))
    (mem : ∀ x, x ∈ S ↔ ∀ i, (fun b => x (finProdFinEquiv (b, i))) ∈ V i) :
    Module.finrank K S ≤ ∑ i, Module.finrank K (V i) := by
  let E : S ≃ₗ[K] ∀ i, V i :=
    { toFun := fun x i => ⟨_, (mem x).1 x.2 i⟩
      invFun := fun y => ⟨(fun q : Fin n × Fin d => (y q.2).1 q.1) ∘ finProdFinEquiv.symm,
        (mem _).2 fun i => (funext fun b => congrArg (fun q : Fin n × Fin d => (y q.2).1 q.1)
          (finProdFinEquiv.symm_apply_apply (b, i)) : _ = (y i).1).symm ▸ (y i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (funext fun l => congrArg x.1 (finProdFinEquiv.apply_symm_apply l))
      right_inv := fun y => funext fun i => Subtype.ext (funext fun b =>
        congrArg (fun q : Fin n × Fin d => (y q.2).1 q.1) (finProdFinEquiv.symm_apply_apply (b, i))) }
  exact E.finrank_eq.trans_le (finrank_pi_le _)

theorem deRham_and_hasHodgeTateWeights_sum (hL : T.HodgeTateDeRhamProperties p) (hd : 0 < d) {ρ : Fin d → LRep p n} {τ : LRep p (n * d)}
    (e : ∀ g, (τ g).val = blk fun i => (ρ i g).val) (h : ∀ i, DeR H (ρ i)) :
    DeR H τ ∧ ∀ γ (M : Fin d → Multiset ℤ), (∀ i, HasHT H (ρ i) γ (M i)) → HasHT H τ γ (∑ i, M i) := by
  have dτ : DeR H τ := by
    choose W hW using fun i => (h i).2
    refine ⟨⟨(h ⟨0, hd⟩).1.1, fun a ha b hb => Units.ext ?_, ?_⟩,
      Units.map blk.toMonoidHom (MulEquiv.piUnits.symm W), fun g hg => ?_⟩
    · rw [Units.val_mul, e, e, e, ← map_mul]
      exact congrArg blk (funext fun i => congrArg Units.val ((h i).1.2.1 a ha b hb))
    · simp only [e]
      exact (continuous_id.matrix_blockDiagonal.matrix_reindex _ _).comp_continuousOn
        (continuousOn_pi.2 fun i => (h i).1.2.2)
    · change act _ _ _ (blk fun i => (W i).val) = blk fun i => (W i).val
      rw [act, e, blk_map _ (map_zero _), blk_map _ (map_zero _), ← map_mul]
      exact congrArg blk (funext fun i => hW i g hg)
  refine ⟨dτ, fun γ M hM => ?_⟩
  obtain ⟨M', c, w⟩ := (hL.hodgeTateOfDeRham _ _ _ dτ).2 γ
  suffices M' = ∑ i, M i from this ▸ w
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun a => ?_) (by
    rw [c, Multiset.card_sum]; simp [fun i => (hM i).card (hL.hodgeTateOfDeRham _ _ _ (h i)), mul_comm])
  have mem : ∀ x, x ∈ HodgeTateSpace H τ γ a ↔ ∀ i, (fun b => x (finProdFinEquiv (b, i))) ∈ HodgeTateSpace H (ρ i) γ a :=
    fun x => by
      refine ⟨fun hx i => ⟨fun g hg => funext fun b => ?_, fun c hc l => hx.2 c hc _⟩,
        fun hx => ⟨fun g hg => funext fun l => ?_, fun c hc l => ?_⟩⟩
      · have := congrFun (hx.1 g hg) (finProdFinEquiv (b, i))
        rwa [e, blk_map _ (map_zero _), Pi.smul_apply, blk_mulVec] at this
      · obtain ⟨⟨b, i⟩, rfl⟩ := finProdFinEquiv.surjective l
        rw [e, blk_map _ (map_zero _), Pi.smul_apply, blk_mulVec]
        exact congrFun ((hx i).1 g hg) b
      · obtain ⟨⟨b, i⟩, rfl⟩ := finProdFinEquiv.surjective l
        exact (hx i).2 c hc b
  rw [w a, Multiset.count_sum']
  exact (finrank_blk_le _ _ mem).trans (Finset.sum_congr rfl fun i _ => hM i a).ge

theorem exists_ext (τ : k →+* Qp p) : ∃ j : Qb →+* Qp p, ∀ a : k, j a = τ a := by
  let _ := τ.toAlgebra
  exact ⟨(IsAlgClosed.lift (R := k) (S := Qb) (M := Qp p)).toRingHom,
    fun a => (IsAlgClosed.lift (R := k) (S := Qb) (M := Qp p)).commutes a⟩

theorem ht_eq {r : Rep n (Ql p)} {τ : k →+* Ql p} {M} (h : ∀ j : Qb →+* Ql p, (∀ a : k, j a = τ a) →
    HasHT ((Gal k).comap (res j)) (fun γ => r (res j γ)) 1 M) : ht k r τ = M :=
  have ⟨j, hj⟩ := exists_ext τ
  (Classical.epsilon_spec (p := fun M => ∀ j : Qb →+* Ql p, (∀ a : k, j a = τ a) →
    HasHT ((Gal k).comap (res j)) (fun γ => r (res j γ)) 1 M) ⟨M, h⟩ j hj).uniq (h j hj)

theorem ht_spec (hL : T.HodgeTateDeRhamProperties p) {r : Rep n (Ql p)} (hr : IsHom (Gal k) r) (h : isHodgeTateAboveEll k r)
    {τ : k →+* Ql p} (j : Qb →+* Ql p) (e : ∀ a : k, j a = τ a) :
    HasHT ((Gal k).comap (res j)) (fun γ => r (res j γ)) 1 (ht k r τ) := by
  obtain ⟨M, -, w⟩ := (h j).2 1
  rwa [ht_eq (M := M) fun j' e' => ?_]
  obtain ⟨s, rfl⟩ := exists_comp j j'
  have m : s ∈ Gal k := mem_Gal.2 fun x hx => j.injective ((e' ⟨x, hx⟩).trans (e ⟨x, hx⟩).symm)
  have c : ∀ γ, res (j.comp (s : Qb →+* Qb)) γ ∈ Gal k → res j γ ∈ Gal k := fun γ a => by
    rw [res_comp] at a
    simpa [mul_assoc] using mul_mem (mul_mem m a) (inv_mem m)
  refine (((local_properties_restrict_iso hL (h (j.comp (s : Qb →+* Qb))).1.1 (H := (Gal k).comap (res j)) c (X := (r s)⁻¹) fun g hg => ?_).2.2.2.1 (h j)).2 _ _).1 w
  rw [res_comp, hr _ (mul_mem (inv_mem m) (c g hg)) _ m, hr _ (inv_mem m) _ (c g hg), hr.inv m, inv_inv]

theorem ht_res (hL : T.HodgeTateDeRhamProperties p) [FiniteDimensional ℚ k'] (le : k ≤ k') {r r' : Rep n (Ql p)}
    (hr : IsHom (Gal k) r) (e : Iso (Gal k') r r') (h : isHodgeTateAboveEll k r) : isHodgeTateAboveEll k' r' ∧
    ∀ τ, ht k' r' τ = ht k r (τ.comp (IntermediateField.inclusion le).toRingHom) := by
  have R := fun j : Qb →+* Ql p => (local_properties_restrict_iso hL (H' := (Gal k').comap (res j))
    (ρ' := fun γ => r' (res j γ)) ((isOpen_Gal k').preimage (res_cont j))
    (fun _ a => Gal_anti le a) fun _ a => e.choose_spec _ a).2.2.2.1 (h j)
  exact ⟨fun j => (R j).1, fun τ => ht_eq fun j hj => ((R j).2 _ _).1
    (ht_spec hL hr h j fun a => hj ⟨a, le a.2⟩)⟩

theorem isHT_kronecker_and_ht_eq_bind (hL : T.HodgeTateDeRhamProperties p) {n' : ℕ} {r : Rep n (Ql p)} {r' : Rep n' (Ql p)}
    {t : Rep (n * n') (Ql p)} (hr : IsHom (Gal k) r) (hr' : IsHom (Gal k) r') (e : ∀ g ∈ Gal k,
      (t g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv ((r g).val ⊗ₖ (r' g).val))
    (h : isHodgeTateAboveEll k r) (h' : isHodgeTateAboveEll k r') : isHodgeTateAboveEll k t ∧
    ∀ τ, ht k t τ = (ht k r τ).bind fun a => (ht k r' τ).map (a + ·) := by
  have R := fun j : Qb →+* Ql p => (hL.tens n n' _ _ _ (fun γ => t (res j γ))
    fun _ a => e _ a).2.2 (h j) (h' j)
  exact ⟨fun j => (R j).1, fun τ => ht_eq fun j hj => (R j).2 _ _ _
    (ht_spec hL hr h j hj) (ht_spec hL hr' h' j hj)⟩

theorem exists_finite_cris_of_crys_pullL (hL : T.HodgeTateDeRhamProperties p) (h : Ind j P) [FiniteDimensional ℚ k] {ρ : Rep n (Ol p)}
    (c : Crys H (localPullbackRep j ρ)) : ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ cris n p k' P ρ :=
  have ⟨k', a, b, le⟩ := sub_fld h k c.1.1
  ⟨k', a, b, cris_one hL h b ((local_properties_restrict_iso hL (isOpen_localGaloisSubgroup h k') le (X := 1) (by simp)).1 c)⟩

theorem padicHodgeFacts_of_weilDeligneProperties (hL : ∀ (p : ℕ) [Fact p.Prime], T.HodgeTateDeRhamProperties p) (hW : ∀ (p : ℕ) [Fact p.Prime], T.WeilDeligneProperties p) :
    AutomorphicRepresentationsGL.PadicHodgeFacts where
  emb l _ P j hP hl := by
    refine ⟨fun h => ?_, by rintro ⟨g, hg, rfl⟩; exact ind_j0 hP hl hg⟩
    obtain ⟨s, rfl⟩ := exists_comp (AutomorphicRepresentationsGL.j0 l P) j
    have h0 : Ind (AutomorphicRepresentationsGL.j0 l P) P := Classical.epsilon_spec (exists_ind hP hl)
    exact ⟨s, mem_Dec_of fun x => (h0 _).trans (h x).symm, rfl⟩
  emb' l _ := (trans l).ind
  deRhamRestrict n l _ k k' P ρ ρ' M a le fd _ e d := dR_of_forall_deR_hasHT ⟨fd, d.1.2.1, d.1.2.2.1⟩ fun j hj => by
    obtain ⟨X, e⟩ := e
    have t : ∀ g ∈ localGaloisComap j k P, (AutomorphicRepresentationsGL.twE (gen ρ) a (res j g)).val =
        ((epsL g ^ a : (Qp l)ˣ) : Qp l) • (localPullbackRep j ρ g).val := fun g _ => by
      rw [AutomorphicRepresentationsGL.twE, toGL_val', eps_res, Units.val_zpow_eq_zpow_val]; rfl
      rw [eps_res, ← Units.val_zpow_eq_zpow_val]; exact (epsL g ^ a • gen ρ (res j g)).isUnit
    have d1 := ((hL l).twist n _ _ _ a t).2.2.1 (d.2 j hj).1
    have r := local_properties_restrict_iso (hL l) (isOpen_localGaloisSubgroup hj k') (H := localGaloisComap j k P) (ρ' := localPullbackRep j ρ') (X := X⁻¹)
      (ρ := fun g => AutomorphicRepresentationsGL.twE (gen ρ) a (res j g)) (fun _ a => loc_mono le a) fun g hg => by
        rw [e _ hg, localPullbackRep]; group
    exact ⟨r.2.2.1 d1, ((r.2.2.2.1 ((hL l).hodgeTateOfDeRham _ _ _ d1)).2 _ _).1
      (hasHT_of_epsL_zpow_twist (hL l) a t (d.2 j hj).2)⟩
  deRhamWeightsUnique n l _ k P ρ M M' d d' j hj :=
    ⟨(d.2 j hj).2.uniq (d'.2 j hj).2, (d.2 j hj).2.card ((hL l).hodgeTateOfDeRham _ _ _ (d.2 j hj).1)⟩
  deRhamConj n l _ k P ρ M s e d := by
    have := (move (hL l) (k := k) (k' := k) (P := s • P) (s := s⁻¹) (by
      have a := Ind.smul (exists_ind d.1.2.1 d.1.2.2.1).choose_spec
      rw [inv_smul_smul]; exact ⟨d.1.1, a.max, Ind.mem a⟩) (fun g hg => ?_) ρ).2 M d
    · simpa using this
    · rw [inv_smul_smul] at hg
      rw [inv_inv]
      exact ⟨mem_Dec_smul.2 (by simpa [mul_assoc] using hg.1), (e g).1 hg.2⟩
  deRhamDirectSum n d l _ k P ρ M hd h := dR_of_forall_deR_hasHT (h ⟨0, hd⟩).1.at fun j hj => by
    have := deRham_and_hasHodgeTateWeights_sum (hL l) hd (τ := localPullbackRep j (AutomorphicRepresentationsGL.bd ρ)) (fun g => by
      change (AutomorphicRepresentationsGL.toGL (blk fun i => (ρ i (res j g)).val)).val.map _ = _
      rw [toGL_val' (M := blk fun i => (ρ i (res j g)).val) (Units.map blk.toMonoidHom (MulEquiv.piUnits.symm fun i => ρ i (res j g))).isUnit,
        blk_map _ (map_zero _)]; rfl) fun i => ((h i).2 j hj).1
    exact ⟨this.1, this.2 _ _ fun i => ((h i).2 j hj).2⟩
  deRhamTensor₂ n n' l _ k P ρ ρ' t M M' e := (cris_and_dR_tensor (hL l) e).2 M M'
  crystalline_tensor n n' l _ k P ρ ρ' t e := (cris_and_dR_tensor (hL l) e).1
  cris_res n l _ k k' P ρ ρ' le fd _ e := cris_res (hL l) fd (loc_mono le) e.symm
  cris_dR n l _ k P ρ c := exists_deRham_weights (hL l) c.1.at fun j hj => (hL l).cris_dR _ _ _ (c.2 j hj)
  hw n l _ k P χ M d g hg := dR_weights_comp_eq_map_hw (hL l) d hg
  wd_cris n l _ k P ρ V w := by
    have := w.1.1
    obtain ⟨j, h⟩ := exists_ind w.1.2.1 w.1.2.2.1
    obtain ⟨a, b, -⟩ := (hW l).cris n _ _ _ _ (w.2 j h)
    refine ⟨⟨fun ⟨k', le, _, c⟩ => a.1 ⟨_, fun _ x => loc_mono le x, c.2 j h⟩,
      fun z => (a.2 z).elim fun _ c => exists_finite_cris_of_crys_pullL (hL l) h c.2⟩, fun c g hg => ?_⟩
    obtain ⟨γ, e⟩ := res_surj h.max h (Ine_le_Dec P hg.1)
    have := b (semistable_of_crystalline (c.2 j h)) γ ((mem_localGaloisSubgroup_iff h).2 (e ▸ hg.2)) ((res_mem_inertia_iff_degree_zero h γ).1 (e ▸ hg.1))
    simpa [e, WeilDeligneTheory.subgroupExtendByZero₃] using this
  potentiallyCrystallineCharacter n l _ k P θ hn := by
    rintro ⟨k', le, fd, c⟩
    refine ⟨k', le, fd, cris_mk c.1.at fun j hj => ?_⟩
    have := c.2 j hj
    rw [pullback_diagonal] at this ⊢
    exact ((hL l).diag n _ _ this.1.1).1.1 this ⟨0, hn⟩
  ht n l _ k ρ r H e d := by
    have R : ∀ j : Qb →+* Ql l, IsHodgeTateLocal ((Gal k).comap (res j)) (fun γ => r (res j γ)) ∧ HasHT
        ((Gal k).comap (res j)) (fun γ => r (res j γ)) 1 (H (j.comp (algebraMap k Qb))) := fun j => by
      obtain ⟨P, h⟩ := exists_P j
      obtain ⟨a, b⟩ := (d P h.max (Ind.mem h)).2 j h
      rw [show localGaloisComap j k P = (Gal k).comap (res j) from Subgroup.ext fun _ => mem_localGaloisSubgroup_iff h] at a b
      have := (local_properties_restrict_iso (hL l) a.1.1 le_rfl (ρ' := fun γ => r (res j γ))
        fun _ a => e.choose_spec _ a).2.2.2.1 ((hL l).hodgeTateOfDeRham _ _ _ a)
      exact ⟨this.1, (this.2 _ _).1 b⟩
    exact ⟨fun j => (R j).1, fun τ => ht_eq fun j hj =>
      (show j.comp (algebraMap k Qb) = τ from RingHom.ext hj) ▸ (R j).2⟩

section
open SymmetricPowerDeduction AutomorphicRepresentationsGL
variable (hL : ∀ (p : ℕ) [Fact p.Prime], T.HodgeTateDeRhamProperties p) {ι : PrimeWithPadicComplexIso} {F K : TotallyRealSubfield}
theorem ofGaloisRep_val₂ (r : MatrixGaloisRep ι K) {g : G} (hg : g ∈ CharactersWithLocalConditions.Gal K.K) : (ofG r g).val = r.ρ ⟨g, hg⟩ := by
  have : WeilDeligneTheory.subgroupExtendByZero₃ (fun h => r.ρ h) g = r.ρ ⟨g, hg⟩ := dif_pos hg
  rw [ofG, this, toGL_val' ((Group.isUnit _).map r.ρ)]
theorem isHom_ofGaloisRep₂ (r : MatrixGaloisRep ι K) : IsHom (CharactersWithLocalConditions.Gal K.K) (ofG r) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, ofGaloisRep_val₂ r ha, ofGaloisRep_val₂ r hb, ofGaloisRep_val₂ r (mul_mem ha hb), ← map_mul]; rfl)
include hL
theorem ht_iso_half (r r' : MatrixGaloisRep ι K) (e : r.Iso r') (h : galoisHodgeTateData₂.IsHodgeTate₂ r) :
    galoisHodgeTateData₂.IsHodgeTate₂ r' ∧ ∀ v, galoisHodgeTateData₂.HT r v = galoisHodgeTateData₂.HT r' v := by
  obtain ⟨n, ρ⟩ := r
  obtain ⟨n', ρ'⟩ := r'
  obtain ⟨A, B, h1, h2, h3⟩ := e
  obtain rfl : n = n' := by simpa using Matrix.square_of_invertible A B h1 h2
  have := K.fd
  have := ht_res (hL ι.l) le_rfl (r' := ofG ⟨n, ρ'⟩) (isHom_ofGaloisRep₂ ⟨n, ρ⟩) ⟨⟨B, A, h2, h1⟩, fun g hg =>
    Units.ext (by
      rw [Units.val_mul, Units.val_mul, ofGaloisRep_val₂ _ hg, ofGaloisRep_val₂ _ hg, Units.inv_mk, mul_assoc]
      erw [h3]
      rw [← mul_assoc, h2, one_mul])⟩ h
  exact ⟨this.1, fun v => (this.2 (ι.e.symm.toRingHom.comp v.embedding)).symm⟩
theorem ht_res_half (le : F ≤ K) (r : MatrixGaloisRep ι F) (h : galoisHodgeTateData₂.IsHodgeTate₂ r) :
    galoisHodgeTateData₂.IsHodgeTate₂ (r.res le) ∧ ∀ w, galoisHodgeTateData₂.HT (r.res le) w = galoisHodgeTateData₂.HT r (w.comap (SymmetricPowerDeduction.incl le)) := by
  have := K.fd
  have := ht_res (hL ι.l) (k := F.K) (k' := K.K) le (r' := ofG (r.res le)) (isHom_ofGaloisRep₂ r)
    (iso_of_eq fun g hg => Units.ext ((ofGaloisRep_val₂ _ hg).trans (ofGaloisRep_val₂ r (Gal_anti le hg)).symm)) h
  refine ⟨this.1, fun w => (this.2 _).trans (congrArg _ ?_)⟩
  have := F.tr
  rw [NumberField.InfinitePlace.comap_embedding_of_isReal _ (NumberField.IsTotallyReal.isReal _)]
  rfl
theorem isHT_ten_and_HT_ten_eq_bind (r r' : MatrixGaloisRep ι K) (h : galoisHodgeTateData₂.IsHodgeTate₂ r) (h' : galoisHodgeTateData₂.IsHodgeTate₂ r') :
    galoisHodgeTateData₂.IsHodgeTate₂ (r.kroneckerTensorProduct r') ∧
      ∀ v, galoisHodgeTateData₂.HT (r.kroneckerTensorProduct r') v = (galoisHodgeTateData₂.HT r v).bind fun a => (galoisHodgeTateData₂.HT r' v).map (a + ·) := by
  have := isHT_kronecker_and_ht_eq_bind (hL ι.l) (t := ofG (r.kroneckerTensorProduct r')) (isHom_ofGaloisRep₂ r) (isHom_ofGaloisRep₂ r') (fun g hg => by
    rw [ofGaloisRep_val₂ r hg, ofGaloisRep_val₂ r' hg]; exact ofGaloisRep_val₂ (r.kroneckerTensorProduct r') hg) h h'
  exact ⟨this.1, fun v => this.2 _⟩
end

end PadicHodge
