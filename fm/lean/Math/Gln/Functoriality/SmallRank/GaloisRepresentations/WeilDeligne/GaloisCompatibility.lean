import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.AttachedRepresentation
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory
variable {ι : PrimeWithPadicComplexIso} {F K : TotallyRealSubfield} {R : Rest}

def rr (r : MatrixGaloisRep ι K) : G → Mat r.n ι.k := subgroupExtendByZero₃ fun g => r.ρ g
def rc (r : MatrixGaloisRep ι K) : G → Mat r.n ℂ := fun g => (rr r g).map ι.e.toRingHom
lemma extendedRep_of_mem (r : MatrixGaloisRep ι K) {g} (h : g ∈ CharactersWithLocalConditions.Gal K.K) : rr r g = r.ρ ⟨g, h⟩ := subgroupExtendByZero_of_mem₂ _ h
lemma isHom_rr (r : MatrixGaloisRep ι K) : IsHom (CharactersWithLocalConditions.Gal K.K) (rr r) := fun a ha b hb => by
  rw [extendedRep_of_mem r ha, extendedRep_of_mem r hb, extendedRep_of_mem r (mul_mem ha hb), ← map_mul]; rfl
lemma extendedRep_one (r : MatrixGaloisRep ι K) : rr r 1 = 1 := (extendedRep_of_mem r (one_mem _)).trans (map_one r.ρ)
lemma rc_hom (r : MatrixGaloisRep ι K) : IsHom (CharactersWithLocalConditions.Gal K.K) (rc r) := fun a ha b hb => by
  rw [rc, isHom_rr r a ha b hb, Matrix.map_mul]; rfl
lemma rc_one (r : MatrixGaloisRep ι K) : rc r 1 = 1 := by simp [rc, extendedRep_one]
lemma continuousOn_extendedRep {r : MatrixGaloisRep ι K} (h : r.IsContinuousRep) : ContinuousOn (rr r) (CharactersWithLocalConditions.Gal K.K) :=
  continuousOn_iff_continuous_restrict.2 (Continuous.congr h fun g => (extendedRep_of_mem r g.2).symm)
lemma place_dvd_iff_mem (v : TotallyRealFieldFinitePlace K) (p : ℕ) : Dv v p ↔ (p : Zb) ∈ (pt K v).P := by
  rw [← nat_mem_under K.K, Dv, ← show _ = v.asIdeal from (pt K v).ov]; rfl
lemma tw_cont {χ : GG K →* ℂˣ} {L : TotallyRealSubfield} (h : TrivOn χ L) : Continuous fun g => ι.e.symm (χ g) := by
  refine continuous_of_continuousAt_one (ι.e.symm.toMonoidHom.comp ((Units.coeHom ℂ).comp χ)) ?_
  have := L.fd
  refine continuousAt_const (y := 1) |>.congr (Filter.eventually_of_mem
    (((isOpen_Gal L.K).preimage continuous_subtype_val).mem_nhds (CharactersWithLocalConditions.Gal L.K).one_mem) fun g hg => ?_)
  simp [h g hg]
lemma irred_map {E E' H : Type} [Field E] [Field E'] [Group H] (e : E ≃+* E') {n} {ρ : H →* Mat n E}
    {ρ' : H →* Mat n E'} (h : ∀ g, ρ' g = (ρ g).map e.toRingHom) (i : Irred ρ') : Irred ρ := by
  refine ⟨i.1, fun U hU => ?_⟩
  let U' : Submodule E' (Fin n → E') :=
    { carrier := {v | (fun i => e.symm (v i)) ∈ U}
      add_mem' := fun a b => by simpa [Pi.add_def] using U.add_mem a b
      zero_mem' := by simpa [Pi.zero_def] using U.zero_mem
      smul_mem' := fun c v a => by simpa [Pi.smul_def] using U.smul_mem (e.symm c) a }
  refine (i.2 U' fun g v hv => ?_).imp (fun h => ?_) fun h => ?_
  · have := hU g _ hv
    simp [U', h, Matrix.mulVec, dotProduct]; exact this
  · refine (Submodule.eq_bot_iff _).2 fun v hv => funext fun i => ?_
    have := congrFun ((Submodule.eq_bot_iff _).1 h (fun i => e (v i)) (by simpa [U'] using hv)) i
    simpa using this
  · refine Submodule.eq_top_iff'.2 fun v => ?_
    simpa [U'] using Submodule.eq_top_iff'.1 h fun i => e (v i)

variable (hW : T.Weil) (hG : T.GrothendieckMonodromyTheorem)
include hG in
lemma algebraicWeilDeligne_wd {r : MatrixGaloisRep ι K} (h : r.IsContinuousRep) {v} (hv : ¬ Dv v ι.l) :
    AlgebraicWeilDeligne (rr r) (wd (pt K v).k (pt K v).P (rr r)) :=
  IsAttachedWeilDeligne.awd (Classical.epsilon_spec (hG ι.l r.n (pt K v) (rr r) (mt (place_dvd_iff_mem v _).2 hv)
    (fun a ha b hb => isHom_rr r a ha.2 b hb.2) (extendedRep_one r) ((continuousOn_extendedRep h).mono fun _ h => h.2)).1)
include hG in
lemma exists_algebraicWeilDeligne_par_eq {r : MatrixGaloisRep ι K} (h : r.IsContinuousRep) {v} (hv : ¬ Dv v ι.l) :
    ∃ V : WeilDeligneRep₂ (pt K v).k (pt K v).P ℂ r.n, AlgebraicWeilDeligne (rc r) V ∧ (world R).WD r v = V.par :=
  ⟨_, (algebraicWeilDeligne_wd hG h hv).map ι.e.toRingHom, rfl⟩
include hW hG
lemma wd_eq {r : MatrixGaloisRep ι K} (h : r.IsContinuousRep) {v} (hv : ¬ Dv v ι.l) {V : WeilDeligneRep₂ (pt K v).k (pt K v).P ℂ r.n}
    (a : AlgebraicWeilDeligne (rc r) V) : (world R).WD r v = V.par :=
  a.par_eq hW (rc_hom r) (rc_one r) ((algebraicWeilDeligne_wd hG h hv).map ι.e.toRingHom)

lemma gal_iso (r r' : MatrixGaloisRep ι K) (h : r.IsContinuousRep) (h' : r'.IsContinuousRep) (i : r.Iso r') (v) (hv : ¬ Dv v ι.l) :
    (world R).WD r v = (world R).WD r' v := by
  obtain ⟨n, ρ⟩ := r
  obtain ⟨n', ρ'⟩ := r'
  obtain ⟨A, B, h1, h2, h3⟩ := i
  obtain rfl : n = n' := by
    have := Matrix.trace_mul_comm A B
    rw [h1, h2] at this; simpa using this
  obtain ⟨V, a, e⟩ := exists_algebraicWeilDeligne_par_eq (R := R) hG h hv
  let X : GL (Fin n) ℂ := ⟨B.map ι.e.toRingHom, A.map ι.e.toRingHom, by
    rw [← Matrix.map_mul, h2]; simp, by rw [← Matrix.map_mul, h1]; simp⟩
  let V' : WeilDeligneRep₂ (pt K v).k (pt K v).P ℂ n :=
    { ρ := WeilDeligneTheory.cmp V.ρ X.val X.inv X.val_inv fun _ _ => by rw [X.inv_val, mul_one]
      N := X.val * V.N * X.inv
      smooth := V.smooth.imp fun N b => ⟨b.1, fun g u v => by
        show X.val * V.ρ g * X.inv = 1
        rw [b.2 g u v, mul_one, X.val_inv]⟩
      nil := V.nil.imp fun j hj => by simpa [hj] using Units.conj_pow X V.N j
      rel := fun w => by
        show X.val * V.ρ w * X.inv * _ = _ • (_ * (X.val * V.ρ w * X.inv))
        simp only [mul_assoc, ← mul_assoc X.inv, X.inv_val, one_mul]
        rw [← mul_assoc (V.ρ w), V.rel]; simp [mul_assoc] }
  have ke : ∀ c : ℂ, IsNilpotent.exp (c • V'.N) = X.val * IsNilpotent.exp (c • V.N) * X.inv := fun c => by
    rw [← cmp_exp X.val_inv (by rw [X.inv_val, one_mul, mul_one]) (V.nil.smul c)]; simp [V']
  have kr : ∀ g ∈ CharactersWithLocalConditions.Gal K.K, rc ⟨n, ρ'⟩ g = X.val * rc ⟨n, ρ⟩ g * X.inv := fun g hg => by
    simp only [rc, extendedRep_of_mem _ hg, X, ← Matrix.map_mul]
    rw [mul_assoc, h3, ← mul_assoc, h2, one_mul]
  have a' : AlgebraicWeilDeligne (rc ⟨n, ρ'⟩) V' := by
    obtain ⟨t, N, t1, t2, t3⟩ := a.t
    refine ⟨fun w => (a.w w).imp fun c hc => ?_, t, N, t1, fun σ u v => by rw [kr σ u.2, t2 σ u v, ke], t3⟩
    rw [kr _ ((hW.le _).2 w.2).2, hc, ke]
    show _ = X.val * V.ρ w * X.inv * _
    simp only [mul_assoc, ← mul_assoc X.inv, X.inv_val, one_mul]
  rw [e, wd_eq hW hG h' hv a']
  refine WeilDeligneTheory.P.par_ext (WeilDeligneTheory.P.prim_iso ⟨X, ?_, fun w => ?_⟩)
  · exact (show X.val * V.N * X.inv * X.val = _ by rw [mul_assoc, X.inv_val, mul_one]).symm
  · exact (show X.val * V.ρ w * X.inv * X.val = _ by rw [mul_assoc, X.inv_val, mul_one]).symm

lemma gal_res (h : F ≤ K) (r : MatrixGaloisRep ι F) (c : r.IsContinuousRep) (w) (hw : ¬ Dv w ι.l) : (world R).WD (r.res h) w =
    restrictParameter (W := world R) h (.inl (finitePlaceBelow h w)) (.inl w) ((world R).WD r (finitePlaceBelow h w)) := by
  have o := liesOver_point_below hW h w
  obtain ⟨V, a, e⟩ := exists_algebraicWeilDeligne_par_eq (R := R) hG c (v := finitePlaceBelow h w) fun x =>
    hw ((place_dvd_iff_mem _ _).2 (Same.nat ⟨_, o.mem, o.eq⟩ ((place_dvd_iff_mem _ _).1 x)))
  obtain ⟨V', a', e'⟩ := exists_algebraicWeilDeligne_par_eq (R := R) (r := r.res h) hG (c.comp (continuous_inclusion (GG_antitone h))) hw
  rw [e, e']
  refine a.par_res hW o (rc_hom r) (rc_one r) (a'.congr hW fun g hg => ?_)
  rw [rc, rc, extendedRep_of_mem _ hg, extendedRep_of_mem _ (Gal_anti h hg)]; rfl

lemma galois_weilDeligne_tensor_eq_tenP (r r' : MatrixGaloisRep ι K) (h : r.IsContinuousRep) (h' : r'.IsContinuousRep) (v) (hv : ¬ Dv v ι.l) :
    (world R).WD (r.kroneckerTensorProduct r') v = tenP ((world R).WD r v) ((world R).WD r' v) := by
  obtain ⟨R₁, I₁, R₂, I₂, h1, h2, h3, h4, h5⟩ := exists_blocks ι.k r.n r'.n
  let s : MatrixGaloisRep ι K := ⟨r.n + r'.n,
    { toFun := fun g => I₁ * r.ρ g * R₁ + I₂ * r'.ρ g * R₂
      map_one' := by simp [h5]
      map_mul' := fun a b => by
        simp only [map_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R₁,
          ← Matrix.mul_assoc R₂, h1, h2, h3, h4]; simp }⟩
  have hs : s.IsContinuousRep := ((continuous_const.matrix_mul h).matrix_mul continuous_const).add
    ((continuous_const.matrix_mul h').matrix_mul continuous_const)
  obtain ⟨V₁, V₂, a, b, c⟩ := AlgebraicWeilDeligne.tensor₄ hW (r := rr r) (r' := rr r') h1 h2 h3 h4
    ((algebraicWeilDeligne_wd hG hs hv).congr hW fun g hg => by simp only [extendedRep_of_mem _ hg]; rfl)
  have ht : (r.kroneckerTensorProduct r').IsContinuousRep := continuous_matrix fun i j =>
    (h.matrix_elem _ _).mul (h'.matrix_elem _ _)
  rw [wd_eq hW hG h hv (a.map _), wd_eq hW hG h' hv (b.map _), wd_eq hW hG ht hv
    (((c.congr hW fun g hg => by simp only [extendedRep_of_mem _ hg]; rfl)).map _)]
  refine WeilDeligneTheory.P.parTen (pt K v) _ _ _ _ _ (fun w => ?_) ?_
  · ext i j; simp [WeilDeligneRep₂.map, WeilDeligneRep₂.tensor₃, kr]
  · ext i j; simp [WeilDeligneRep₂.map, WeilDeligneRep₂.tensor₃, kr, Matrix.one_apply, apply_ite ι.e]

omit hG in
lemma exists_isSmoothCharacterBounded_restrict {χ : GG K →* ℂˣ} {L : TotallyRealSubfield} (h : TrivOn χ L) (v : TotallyRealFieldFinitePlace K) : ∃ ψ : (pt K v).W →* ℂ,
    (∀ g : (pt K v).W, (g : G) ∈ CharactersWithLocalConditions.Gal L.K → ψ g = 1) ∧
    restrictConjCharacter (pt K v).W 1 (subgroupExtendByZero₃ fun g => (χ g : ℂ)) = subgroupExtendByZero₃ ψ ∧ IsSmoothCharacterBounded False (pt K v).k (pt K v).P 1 (subgroupExtendByZero₃ ψ) ∧
    ∀ g : (pt K v).W, ψ g = χ ⟨g, ((hW.le _).2 g.2).2⟩ := by
  let ψ : (pt K v).W →* ℂ := (Units.coeHom ℂ).comp (χ.comp (Subgroup.inclusion fun g hg => ((hW.le _).2 hg).2))
  have h1 : ∀ g : (pt K v).W, (g : G) ∈ CharactersWithLocalConditions.Gal L.K → ψ g = 1 := fun g hg => congrArg Units.val (h ⟨g, _⟩ hg)
  refine ⟨ψ, h1, ?_, ⟨twR ψ 1, ⟨L.K, L.fd, fun g _ hg => by simp [twistRep_apply₅, h1 g hg]⟩, False.elim, ?_⟩,
    fun _ => rfl⟩
  · unfold restrictConjCharacter; congr 1; funext g
    rw [inv_one, one_mul, mul_one]; exact subgroupExtendByZero_of_mem₂ _ ((hW.le _).2 g.2).2
  · unfold ch; congr 1; funext g; simp [twistRep_apply₅]
lemma gal_twist (r : MatrixGaloisRep ι K) (χ : GG K →* ℂˣ) (L : TotallyRealSubfield) (h : r.IsContinuousRep) (hχ : TrivOn χ L) (v)
    (hv : ¬ Dv v ι.l) : (world R).WD (r.twist χ) v =
      tenP ((world R).WD r v) (artinLocalParameters K (subgroupExtendByZero₃ fun g => (χ g : ℂ)) (.inl v)) := by
  obtain ⟨V, a, e⟩ := exists_algebraicWeilDeligne_par_eq (R := R) hG h hv
  obtain ⟨ψ, p1, p2, p3, p4⟩ := exists_isSmoothCharacterBounded_restrict hW hχ v
  obtain ⟨V', a', e'⟩ := a.tw hW ψ L.fd p1 (r' := rc (r.twist χ)) fun g => by
    have hg := ((hW.le _).2 g.2).2
    rw [rc, rc, extendedRep_of_mem _ hg, extendedRep_of_mem _ hg, p4]
    ext i j; simp [MatrixGaloisRep.twist]
  rw [wd_eq (r := r.twist χ) hW hG ((tw_cont (ι := ι) hχ).smul h) hv a', e]
  refine Z_inj hW (pt K v) (funext fun t => funext fun g => ?_)
  rw [e', z_tenP hW, artinLocalParameters, p2, invariant_parameterOfCharacter hW _ p3]

lemma gal_irr (r : MatrixGaloisRep ι K) (u : TotallyRealFieldFinitePlace K) (a x) (h : r.IsContinuousRep) (hv : ¬ Dv u ι.l)
    (e : (world R).WD r u = {(a, x)}) (hl : ((world R).loc K (.inl u)).len a = 1) : r.Irred := by
  obtain ⟨V, b, e'⟩ := exists_algebraicWeilDeligne_par_eq (R := R) hG h hv
  obtain ⟨c, j⟩ := a
  obtain rfl : j = 0 := by have : j + 1 = 1 := hl; omega
  obtain ⟨i, k⟩ := irred_of_par hW b (e'.symm.trans e)
  have := irred_map ι.e (ρ := r.ρ.comp (Subgroup.inclusion fun g hg => ((hW.le (pt K u)).2 hg).2))
    (fun g => by rw [← k, rc, extendedRep_of_mem _ ((hW.le _).2 g.2).2]; rfl) i
  exact ⟨this.1, fun U hU => this.2 U fun g => hU _⟩

lemma gal_cheb (hc : CharactersWithLocalConditions.Chebotarev) (r r' : MatrixGaloisRep ι K) (h : r.IsContinuousRep) (h' : r'.IsContinuousRep) (i : r.Irred)
    (i' : r'.Irred) (e : ∀ᶠ v : TotallyRealFieldFinitePlace K in Filter.cofinite,
      Unr ((world R).WD r v) ∧ (world R).WD r v = (world R).WD r' v) : r.Iso r' := by
  refine bn' i i' (funext fun g => by_contra fun hg => ?_)
  have := K.fd
  have cm : ∀ {s : MatrixGaloisRep ι K}, s.IsContinuousRep → ContinuousOn (fun a => (rr s (g * a)).trace) (CharactersWithLocalConditions.Gal K.K) := fun hs =>
    continuous_id.matrix_trace.comp_continuousOn ((continuousOn_extendedRep hs).comp (continuous_const_mul _).continuousOn
      fun a ha => mul_mem g.2 ha)
  obtain ⟨N, n1, n2, n3, n4⟩ := exists_small ((cm h).sub (cm h')) (s := {0}ᶜ) (isOpen_compl_singleton.mem_nhds
    (by simpa [extendedRep_of_mem _ g.2, sub_eq_zero, trc] using hg)) K.K
  choose p p1 p2 using fun v : TotallyRealFieldFinitePlace K => @exists_prime_under (pt K v).P (pt K v).max
  obtain ⟨Q, q1, q2, -, φ, q3, q4⟩ := hc K.K N n1 (n3.over n2) g g.2 (insert ι.l (e.toFinset.image p)) (by
    simp only [Finset.mem_insert, Finset.mem_image]
    rintro _ (rfl | ⟨v, -, rfl⟩)
    exacts [ι.pr.out, p1 v])
  obtain ⟨w, u, hu, rfl⟩ := exists_pt K q1
  have hw : ¬ Dv w ι.l := fun x => q2 _ (by simp) (Same.nat ⟨u, hu, rfl⟩ ((place_dvd_iff_mem _ _).1 x))
  have hw' := not_not.1 fun x => q2 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem p
    (e.mem_toFinset.2 x))) (Same.nat ⟨u, hu, rfl⟩ (p2 w))
  have c := hW.conj (pt K w) u φ hu
  have m := c.1.1 (mem_weilGroup_of_isFrob q3)
  have key : ∀ {s : MatrixGaloisRep ι K}, s.IsContinuousRep → ι.e (rr s φ).trace = chP (pt K w) ((world R).WD s w) (u⁻¹ * φ * u) :=
    fun {s} hs => by
      obtain ⟨V, a, e⟩ := exists_algebraicWeilDeligne_par_eq (R := R) hG hs hw
      obtain ⟨d, hd⟩ := a.w ⟨_, m⟩
      have := congrArg Matrix.trace hd
      rw [trace_exp (V.rel _) (by
        rw [← c.2, show WeilDeligneTheory.deg (pt K w).k _ φ = 1 from deg_frob q3, zpow_one]; exact_mod_cast (hW.phi (pt K w)).2.2.1.ne') V.nil] at this
      rw [e, WeilDeligneTheory.P.character_par, ch, subgroupExtendByZero_of_mem₂ _ m, ← this, rr, ← character_eq_trace_extendByZero₂, ← character_conj₃ s.ρ hu, character_eq_trace_extendByZero₂]
      exact AddMonoidHom.map_trace ι.e.toRingHom _
  have := n4 ((g : G)⁻¹ * φ) (mul_mem (inv_mem g.2) q3.1) (by simpa using inv_mem q4)
  simp only [Pi.sub_apply, mul_inv_cancel_left, Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero] at this
  exact this (ι.e.injective (by rw [key h, key h', hw'.2]))
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData NumberField
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory
variable {F K : TotallyRealSubfield} {R : Rest}

abbrev characterExtendByZero₃ (χ : GG K →* ℂˣ) : G → ℂ := subgroupExtendByZero₃ fun g => (χ g : ℂ)
lemma chx_conj_eq (χ : GG K →* ℂˣ) {u} (hu : u ∈ CharactersWithLocalConditions.Gal K.K) (g) : characterExtendByZero₃ χ (u⁻¹ * g * u) = characterExtendByZero₃ χ g := by
  have : characterExtendByZero₃ χ = ch (twR ((Units.coeHom ℂ).comp χ) (1 : GG K →* Mat 1 ℂ)) := by
    unfold characterExtendByZero₃ ch; congr 1; funext g; simp [twistRep_apply₅]
  rw [this]; exact character_conj₃ _ hu g
lemma indChar_eq (h : F ≤ K) (χ : GG K →* ℂˣ) {T : Type} [Fintype T] {r : T → G}
    (H : Reps (CharactersWithLocalConditions.Gal F.K) (CharactersWithLocalConditions.Gal K.K) r) {g} (hg : g ∈ CharactersWithLocalConditions.Gal F.K) :
    ∑ τ, characterExtendByZero₃ χ ((r τ)⁻¹ * g * r τ) = indChar _ (chiOf h χ) ⟨g, hg⟩ := by
  rw [← induceCharacter_eq_sum H _ (fun u _ hu => chx_conj_eq χ hu) hg, induceCharacter, subgroupExtendByZero_of_mem₂ _ hg]
  rfl
lemma int_sum {I : Type} [Fintype I] (n : I → ℤ) (x : I → ℂ) (c : ℂ) (h : ∑ i, (n i : ℂ) * x i = c) :
    c + ∑ i, (-n i).toNat • x i = ∑ i, (n i).toNat • x i := by
  rw [← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← Int.toNat_sub_toNat_neg (n i)]
  simp only [neg_sub, Int.toNat_sub_toNat_neg, nsmul_eq_mul]
  rw [← add_mul, ← Int.cast_natCast, ← Int.cast_natCast (n i).toNat, ← Int.cast_add]
  congr 2; omega

lemma transportedInvariant_artinLocalParameters (hW : T.Weil) (h : F ≤ K) {χ : GG K →* ℂˣ} {L : TotallyRealSubfield} (hχ : TrivOn χ L) (t) {Q}
    (hQ : Q.IsMaximal) {g} (hg : g ∈ WW F.K Q) : Th (R := R) (artinLocalParameters K (characterExtendByZero₃ χ)) t Q g = characterExtendByZero₃ χ g := by
  obtain ⟨w, u, hu, rfl⟩ := exists_pt K hQ
  obtain ⟨ψ, -, p2, p3, -⟩ := exists_isSmoothCharacterBounded_restrict hW hχ w
  have o := liesOver_point_below hW h w
  rw [Th_eq hW _ t hu rfl, artinLocalParameters, invariant_parameterOfCharacter hW _ (p2 ▸ p3)]
  by_cases x : u⁻¹ * g * u ∈ (pt K w).W
  · rw [restrictConjCharacter_of_mem x, inv_one, one_mul, mul_one, chx_conj_eq χ hu]
  · rw [restrictConjCharacter_of_not_mem x, ← chx_conj_eq χ hu g]
    refine (subgroupExtendByZero_of_not_mem _ fun y => x ?_).symm
    rw [o.eqW hW]
    exact ⟨(hW.conj o.mid u g (Gal_anti h hu)).1.1 hg, y⟩
lemma Z_ind_chi (hW : T.Weil) (h : F ≤ K) {χ : GG K →* ℂˣ} {L : TotallyRealSubfield} (hχ : TrivOn χ L) (t) (v : TotallyRealFieldFinitePlace F) {g}
    (hg : g ∈ (pt F v).W) : Z (pt F v) (InduceFamily (W := world R) h (artinLocalParameters K (characterExtendByZero₃ χ)) (.inl v)) t g =
      indChar _ (chiOf h χ) ⟨g, ((hW.le _).2 hg).2⟩ := by
  obtain ⟨T, _, r, H⟩ := reps_gal F K
  rw [invariant_induction_eq_sum_transportedInvariant hW h _ t v H, ← indChar_eq h χ H]
  refine Finset.sum_congr rfl fun τ _ => transportedInvariant_artinLocalParameters hW h hχ t (max_smul _ (pt F v).max) ?_
  exact (hW.conj (pt F v) _ _ (inv_mem (H.mem τ))).1.2 (by simpa [mul_assoc] using hg)

def RealParameterOfMultiplicities : ℕ × ℕ →+ locR.Par where
  toFun p := Multiset.replicate p.1 (.inl (false, 0), 0) + Multiset.replicate p.2 (.inl (true, 0), 0)
  map_zero' := rfl
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, Multiset.replicate_add]; abel
def SumDiffHom : ℕ × ℕ →+ ℂ × ℂ where
  toFun p := (p.1 + p.2, p.1 - p.2)
  map_zero' := by simp
  map_add' a b := by ext <;> simp <;> ring
lemma sumDiffHom_injective : Function.Injective SumDiffHom := fun a b e => by
  have h1 : (a.1 : ℂ) + a.2 = b.1 + b.2 := congrArg Prod.fst e
  have h2 : (a.1 : ℂ) - a.2 = b.1 - b.2 := congrArg Prod.snd e
  exact Prod.ext (Nat.cast_injective (R := ℂ) (by linear_combination (h1 + h2) / 2))
    (Nat.cast_injective (R := ℂ) (by linear_combination (h1 - h2) / 2))
lemma conj_mem {φ : Qb →+* ℂ} {c : G} (hc : ∀ z, φ (c z) = starRingEnd ℂ (φ z)) (K : TotallyRealSubfield) (g : G) :
    g⁻¹ * c * g ∈ CharactersWithLocalConditions.Gal K.K := mem_Gal.2 fun x hx => by
  have := congrArg (fun f => f ⟨x, hx⟩) (emb_real K ((twistedEmbedding₃ φ g).comp (algebraMap K.K Qb)))
  have e : c (g x) = g x := φ.injective ((hc _).trans this)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e]; exact g.symm_apply_apply x
lemma artinLocalParameters_real {φ : Qb →+* ℂ} {c : G} (hc : ∀ z, φ (c z) = starRingEnd ℂ (φ z)) (χ : GG K →* ℂˣ) (g : G) :
    ∃ p, artinLocalParameters K (characterExtendByZero₃ χ) (.inr (plR φ K g)) = RealParameterOfMultiplicities p ∧ SumDiffHom p = (1, characterExtendByZero₃ χ (g⁻¹ * c * g)) := by
  obtain ⟨ψ, h1, h2⟩ := Classical.epsilon_spec (p := IsConjAt K.K (plR φ K g))
    ⟨g⁻¹ * c * g, twistedEmbedding₃ φ g, rfl, fun z => by simp [twistedEmbedding₃, hc]⟩
  refine ⟨(_, _), rfl, ?_⟩
  generalize Classical.epsilon (IsConjAt K.K (plR φ K g)) = c' at h2
  obtain ⟨g', hg'⟩ := emb_rel φ ψ
  obtain rfl : twistedEmbedding₃ φ g' = ψ := RingHom.ext hg'
  have hu : g⁻¹ * g' ∈ CharactersWithLocalConditions.Gal K.K := infinitePlace_eq_iff_inv_mul_mem_gal.1 h1.symm
  have e : c' = (g⁻¹ * g')⁻¹ * (g⁻¹ * c * g) * (g⁻¹ * g') := by
    have : g' * c' = c * g' := AlgEquiv.ext fun z => φ.injective ((h2 z).trans (hc _).symm)
    rw [eq_inv_mul_iff_mul_eq.2 this]; group
  have cc : c * c = 1 := AlgEquiv.ext fun z => φ.injective (by simp [hc])
  have m := conj_mem hc K g
  have e1 : characterExtendByZero₃ χ 1 = 1 := (subgroupExtendByZero_of_mem₂ _ (one_mem _)).trans (congrArg Units.val (map_one χ))
  have e2 : characterExtendByZero₃ χ (g⁻¹ * c * g) * characterExtendByZero₃ χ (g⁻¹ * c * g) = 1 := by
    rw [characterExtendByZero₃, subgroupExtendByZero_of_mem₂ _ m, ← Units.val_mul, ← map_mul, ← Units.val_one, ← map_one χ]
    congr 2; ext1
    show g⁻¹ * c * g * (g⁻¹ * c * g) = 1
    rw [mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel_left, ← mul_assoc c, cc]; simp
  rw [e, chx_conj_eq χ hu, e1]
  have f1 : FloorSemiring.floor (1 : ℝ) = 1 := Nat.floor_one
  have f0 : FloorSemiring.floor (0 : ℝ) = 0 := Nat.floor_zero
  rcases mul_self_eq_one_iff.1 e2 with e | e <;> simp [e, SumDiffHom, f0, f1]
lemma ind_chi_real (h : F ≤ K) {φ : Qb →+* ℂ} {c : G} (hc : ∀ z, φ (c z) = starRingEnd ℂ (φ z))
    (χ : GG K →* ℂˣ) (g : G) : ∃ p, InduceFamily (W := world R) h (artinLocalParameters K (characterExtendByZero₃ χ)) (.inr (plR φ F g)) = RealParameterOfMultiplicities p ∧
      SumDiffHom p = (indChar _ (chiOf h χ) 1, indChar _ (chiOf h χ) ⟨_, conj_mem hc F g⟩) := by
  obtain ⟨T, _, r, H⟩ := reps_gal F K
  choose p p1 p2 using fun τ => artinLocalParameters_real hc χ (g * r τ)
  refine ⟨∑ τ, p τ, (induction_real_eq_sum h φ g H _).trans ?_, ?_⟩
  · rw [map_sum]; exact Finset.sum_congr rfl fun τ _ => p1 τ
  · have e1 : characterExtendByZero₃ χ 1 = 1 := (subgroupExtendByZero_of_mem₂ _ (one_mem _)).trans (congrArg Units.val (map_one χ))
    rw [map_sum, ← indChar_eq h χ H, ← indChar_eq h χ H]
    ext <;> simp [p2, Prod.fst_sum, Prod.snd_sum, e1, mul_assoc]

lemma gal_artin (hW : T.Weil) {F₁ : TotallyRealSubfield} (I : Type) [Fintype I] (n : I → ℤ) (E : I → TotallyRealSubfield) (h : ∀ i, F ≤ E i)
    (χ : ∀ i, GG (E i) →* ℂˣ) (hχ : ∀ i, TrivOn (χ i) F₁)
    (e : ∀ g : GG F, ∑ i, (n i : ℂ) * indChar _ (chiOf (h i) (χ i)) g = 1) (v) :
    {((loc F v).one, 0)} + ∑ i, (-n i).toNat • InduceFamily (W := world R) (h i) (artinLocalParameters (E i) (characterExtendByZero₃ (χ i))) v
      = ∑ i, (n i).toNat • InduceFamily (W := world R) (h i) (artinLocalParameters (E i) (characterExtendByZero₃ (χ i))) v := by
  rcases v with v | v
  · refine Z_inj hW (pt F v) (funext fun t => funext fun g => ?_)
    by_cases hg : g ∈ (pt F v).W
    · have := int_sum n _ _ (e ⟨g, ((hW.le _).2 hg).2⟩)
      simp only [← Z_ind_chi (R := R) hW _ (hχ _) t v hg] at this
      rw [map_add, map_sum, map_sum]
      simp only [map_nsmul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      rw [← this]; congr 1
      refine (congrFun (congrFun (Z_single _ _) t) g).trans ?_
      show (trivialIrreducibleWeilCharacter _ _).1 g * nrm _ _ (0 : ℝ) g * sg 0 t = 1
      simp [trivialIrreducibleWeilCharacter_apply hg]
    · rw [Z_not _ _ _ hg, Z_not _ _ _ hg]
  · obtain ⟨φ, -⟩ := exists_ext F.K v.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    obtain ⟨g, rfl⟩ := exists_infinitePlace_eq φ v
    choose p p1 p2 using fun i => ind_chi_real (R := R) (h i) hc (χ i) g
    have : (1, 0) + ∑ i, (-n i).toNat • p i = ∑ i, (n i).toNat • p i := sumDiffHom_injective (by
      simp only [map_add, map_sum, map_nsmul, p2]
      ext
      · simpa [Prod.fst_sum, SumDiffHom] using int_sum n _ _ (e 1)
      · simpa [Prod.snd_sum, SumDiffHom] using int_sum n _ _ (e ⟨_, conj_mem hc F g⟩))
    have := congrArg RealParameterOfMultiplicities this
    simp only [map_add, map_sum, map_nsmul] at this
    simp only [p1]
    exact this

theorem galoisWeilDeligneProperties_of_weil_of_monodromy (hW : T.Weil) (hG : T.GrothendieckMonodromyTheorem) (hc : CharactersWithLocalConditions.Chebotarev) (R : Rest) : T.GaloisWeilDeligneProperties R where
  iso := gal_iso hW hG
  res := gal_res hW hG
  ten := galois_weilDeligne_tensor_eq_tenP hW hG
  twist := gal_twist hW hG
  irr := gal_irr hW hG
  cheb := gal_cheb hW hG hc
  artin := gal_artin hW
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Pointwise NumberField
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory

theorem galoisCompatibility_auxStatement_holds : T.BrauerNesbitt := bn
theorem decomposition_of_weil (hW : T.Weil) : T.Dec := dec' hW
theorem localFacts_of_weil_of_epsilon (hW : T.Weil) (hE : T.EpsLoc) (R : Rest) : SymmetricPowerDeduction.LocalFacts (world R) := localFacts hW hE R
theorem lShape_of_weil_of_epsilon (hW : T.Weil) (hE : T.EpsLoc) (R : Rest) : AutomorphicComparison.LocalFactorShape (world R) := localShape_world hW hE R
theorem galoisWeilDeligneProperties_of_weil_monodromy_chebotarev (hW : T.Weil) (hG : T.GrothendieckMonodromyTheorem) (hc : CharactersWithLocalConditions.Chebotarev) (R : Rest) : T.GaloisWeilDeligneProperties R :=
  galoisWeilDeligneProperties_of_weil_of_monodromy hW hG hc R

variable {R : Rest}
theorem weilDeligneRep_twist (hD : T.GaloisWeilDeligneProperties R) (hA : ArtinMapCompatible R) : ∀ {ι K} (r : MatrixGaloisRep ι K) (χ : GG K →* ℂˣ) (L : TotallyRealSubfield),
    r.IsContinuousRep → TrivOn χ L → ∀ v, ¬ Dv v ι.l →
    (world R).WD (r.twist χ) v = tenP ((world R).WD r v) ((world R).par ((world R).art χ) (.inl v)) :=
  fun r χ L h hχ v hv => (hD.twist r χ L h hχ v hv).trans
    (congrArg (tenP ((world R).WD r v)) (congrFun (hA χ L hχ).2 (.inl v)).symm)
theorem irred_of_weilDeligneRep_eq_singleton (hD : T.GaloisWeilDeligneProperties R) : ∀ {ι K} (r : MatrixGaloisRep ι K) (u : TotallyRealFieldFinitePlace K) a x, r.IsContinuousRep → ¬ Dv u ι.l →
    (world R).WD r u = {(a, x)} → ((world R).loc K (.inl u)).len a = 1 → r.Irred := hD.irr
theorem chebotarev_iso_of_eventually_weilDeligneRep_eq (hD : T.GaloisWeilDeligneProperties R) : ∀ {ι K} (r r' : MatrixGaloisRep ι K), r.IsContinuousRep → r'.IsContinuousRep → r.Irred → r'.Irred →
    (∀ᶠ v : TotallyRealFieldFinitePlace K in Filter.cofinite, Unr ((world R).WD r v) ∧ (world R).WD r v = (world R).WD r' v) →
    r.Iso r' := hD.cheb
theorem rank_artin_character (hA : ArtinMapCompatible R) : ∀ {K} (χ : GG K →* ℂˣ) (L : TotallyRealSubfield), TrivOn χ L →
    (world R).rank ((world R).art χ) = 1 := fun χ L h => (hA χ L h).1
theorem artin_induction_parameters (hD : T.GaloisWeilDeligneProperties R) (hA : ArtinMapCompatible R) (h1 : ∀ K v, R.par (R.one K) v = {((loc K v).one, 0)}) :
    ∀ {F F₁ : TotallyRealSubfield} (I : Type) [Fintype I] (n : I → ℤ) (E : I → TotallyRealSubfield) (h : ∀ i, F ≤ E i)
    (χ : ∀ i, GG (E i) →* ℂˣ), (∀ i, TrivOn (χ i) F₁) →
    (∀ g : GG F, ∑ i, (n i : ℂ) * indChar _ (chiOf (h i) (χ i)) g = 1) →
    (world R).par ((world R).one F) + ∑ i, (-n i).toNat • InduceFamily (h i) ((world R).par ((world R).art (χ i)))
      = ∑ i, (n i).toNat • InduceFamily (h i) ((world R).par ((world R).art (χ i))) := by
  intro F F₁ I _ n E h χ hχ e
  have k : ∀ i, (world R).par ((world R).art (χ i)) = _ := fun i => (hA (χ i) F₁ (hχ i)).2
  funext v
  simp only [k, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  rw [show (world R).par ((world R).one F) v = _ from h1 F v]
  exact hD.artin I n E h χ hχ e v

theorem galoisWeilDeligneProperties_of_chebotarev (hc : CharactersWithLocalConditions.Chebotarev) (R : Rest) : T.GaloisWeilDeligneProperties R := galoisWeilDeligneProperties_of_weil_of_monodromy weil groth hc R
theorem character_decomposition : T.Dec := dec' weil

example (G : GalFacts (world R)) (hD : T.GaloisWeilDeligneProperties R) (hA : ArtinMapCompatible R)
    (h1 : ∀ K v, R.par (R.one K) v = {((loc K v).one, 0)}) : GalFacts (world R) :=
  { G with wd_twist := weilDeligneRep_twist hD hA, wd_irr := irred_of_weilDeligneRep_eq_singleton hD, cheb := chebotarev_iso_of_eventually_weilDeligneRep_eq hD,
           artinCharacter_rank := rank_artin_character hA, artin := artin_induction_parameters hD hA h1 }
end WeilDeligneTheory
end
end
