import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystemLemmas
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLattices
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.AsymptoticRankAgreement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open Classical PeriodBoundGradedLattices.Gd
section
variable {𝒰 : Ultrafilter ℕ} {T T' : ℕ → Type} [∀ j, RkLat (T j)] [∀ j, RkLat (T' j)] {N N' : Type} [RkLat N] [RkLat N']
  (U : RkLat.IsUltra 𝒰 T N) (U' : RkLat.IsUltra 𝒰 T' N')
theorem cls_mono {x y} (h : ∀ᶠ j in (𝒰 : Filter ℕ), x j ≤ y j) : U.cls x ≤ U.cls y :=
  U.cls_le_cls.2 (tendsto_const_nhds.congr' (h.mono fun _ a => (ValLat.rel_of_le a).symm))
theorem valuation_map_eq_of_le_on_classes {M : Type*} [RkLat M] (f g : LengthPreservingMonotoneMap N M) (h : ∀ x, f.f (U.cls x) ≤ g.f (U.cls x)) (y) : f.f y = g.f y := by
  obtain ⟨x, rfl⟩ := U.surj y
  exact ValLat.eq_of_le_of_val_le (h x) ((g.hv _).trans (f.hv _).symm).le
theorem fil_eq {M : Type*} [RkLat M] (f g : LengthPreservingMonotoneMap N M) (h : ∀ x, f.f (U.cls x) ≤ g.f (U.cls x)) (y) : f.fil y = g.fil y :=
  Fil.ext (funext fun _ => valuation_map_eq_of_le_on_classes U f g h _)
def identityValuationMap (N : Type*) [RkLat N] : LengthPreservingMonotoneMap N N := ⟨OrderHom.id, fun _ => rfl, rfl⟩
theorem lim_anti (x : ∀ j, Fil (T j)) : Antitone fun c => U.cls fun j => (x j).step c := fun _ _ l =>
  cls_mono U (.of_forall fun j => (x j).anti l)
theorem fil_lim (f : LengthPreservingMonotoneMap N N') {x y} (hx : Fil.UniformlySquareIntegrable 𝒰 x) (hy : Fil.UniformlySquareIntegrable 𝒰 y)
    (h : ∀ c, f.f (U.cls fun j => (x j).step c) = U'.cls fun j => (y j).step c) : f.fil (U.lim x) = U'.lim y :=
  Fil.ext (funext fun a => by
    rw [LengthPreservingMonotoneMap.fil_step, U.lim_step hx, U'.lim_step hy, map_biInf f.f.monotone f.hv (lim_anti U x)]; simp only [h])
theorem inf_of_sup {M M' : Type*} [RkLat M] [RkLat M'] {e : LengthPreservingMonotoneMap M M'} (h : ∀ x y, e.f (x ⊔ y) = e.f x ⊔ e.f y) : e.Inf := fun x y =>
  ValLat.eq_of_le_of_val_le (e.f.monotone.map_inf_le x y) (by
    have a := ValLat.modular (e.f x) (e.f y)
    rw [← h, e.hv, e.hv, e.hv] at a
    rw [e.hv]; linarith [ValLat.modular x y])
theorem inj_of_inf {M M' : Type*} [RkLat M] [RkLat M'] {e : LengthPreservingMonotoneMap M M'} (h : e.Inf) : Function.Injective e.f := fun x y a =>
  le_antisymm (ValLat.le_of_rel (by rw [ValLat.rel, ← e.hv x, ← e.hv (x ⊓ y), h, a, inf_idem, sub_self]))
    (ValLat.le_of_rel (by rw [ValLat.rel, ← e.hv y, ← e.hv (y ⊓ x), h, a, inf_idem, sub_self]))
theorem dist_toFil_le {P M : Type} [Fintype P] [Nonempty P] [RkLat M] {y z : P → Fil M} {c : ℝ} (h : ∀ p, dist (y p) (z p) ≤ c) :
    dist (FamT.toFil (weightAux P) y) (FamT.toFil (weightAux P) z) ≤ c := by
  refine (abs_le_of_sq_le_sq' ?_ (dist_nonneg.trans (h (Classical.arbitrary _)))).2
  have := Finset.sum_le_sum (s := Finset.univ) fun p _ => pow_le_pow_left₀ dist_nonneg (h p) 2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rw [FamT.dist_toFil]
  exact (inv_mul_le_iff₀ (Nat.cast_pos.2 card_pos)).2 this
end
namespace StableSubobjectLattices
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)} {b : Base}
  (L : StableSubobjectLattices W rp b) {ι κ ν : ExponentialSizeIndexSets b} {j : ℕ}
theorem le_of {x y : L.T ι j} (h : L.e x ≤ L.e y) : x ≤ y :=
  ValLat.le_of_rel (by rw [ValLat.rel, L.val_e, L.val_e, InfHomClass.map_inf, inf_eq_left.2 h, sub_self])
theorem ext' {x y : L.T ι j} (h : L.e x = L.e y) : x = y := le_antisymm (L.le_of h.le) (L.le_of h.ge)
theorem lattice_member_stable (x : L.T ι j) : (rp j).Stb (L.e x) := (L.range_e ι j).le ⟨x, rfl⟩
theorem lift {S} (h : (rp j).Stb S) : ∃ x : L.T ι j, L.e x = S := (L.range_e ι j).ge h
theorem e_inf (x y : L.T ι j) : L.e (x ⊓ y) = L.e x ⊓ L.e y := InfHomClass.map_inf _ x y
theorem e_sup (x y : L.T ι j) : L.e (x ⊔ y) = L.e x ⊔ L.e y := SupHomClass.map_sup _ x y
theorem lattice_directSum_eq (x : ι.ι j → (W j).M.Sub Unit) : L.e ((L.dsV ι j).f x) = HarderNarasimhan.directSumSub fun p => x p.1 := L.e_directSum x
theorem copies_apply_eq_pi (s) (x : L.T ι j) : L.e ((L.cpV ι ν j s).f x) = piS fun q => rn (s q) (L.e x) := 
  (congrArg _ (L.cp_eq _ _)).trans ((L.e_pi _).trans (congrArg _ (funext fun _ => L.e_rn _ _)))
theorem rn_inf (g) : (L.rnV ι j g).Inf := fun x y => L.ext' (by simp only [L.e_rn, L.e_inf, Hom.app_inf])
theorem pi_inf : (L.piV ι ν j).Inf := fun x y => L.ext' (by
  rw [L.e_inf, L.e_pi, L.e_pi, L.e_pi, ← productSub_inf]; exact congrArg _ (funext fun q => L.e_inf (x q) (y q)))
theorem copy_inf₂ (s) : (L.cpV ι ν j s).Inf := fun x y => L.ext' (by simp only [L.copies_apply_eq_pi, L.e_inf, Hom.app_inf, productSub_inf])
theorem directSum_preserves_inf : (L.dsV ι j).Inf := fun x y => L.ext' (by rw [L.e_inf, L.e_directSum, L.e_directSum, L.e_directSum, ← subobjectDirectSum_inf]; rfl)
theorem op_inf (θ : Mat k κ ι) (h) : (L.opV θ h).Inf := inf_of_sup ((L.U ι).surj.forall₂.2 fun x y => by
  rw [← SupHomClass.map_sup (L.U ι).cls, L.op_cls, L.op_cls, L.op_cls, ← SupHomClass.map_sup]
  exact congrArg _ (funext fun j => L.ext' (by simp only [Pi.sup_apply, L.e_sup, L.e_mp, Sub.map_sup])))
theorem op_eq {θ : Mat k κ ι} (h : IsQuasiIsomorphism₂ θ) : L.op θ = (L.opV θ h).fil := funext fun _ => dif_pos h
theorem cls_le {x y : ∀ j, L.T ι j} (h : ∀ᶠ j in (b.U : Filter ℕ), L.e (x j) ≤ L.e (y j)) : (L.U ι).cls x ≤ (L.U ι).cls y :=
  cls_mono _ (h.mono fun _ => L.le_of)
theorem mp_nr {θ θ' : Mat k κ ι} (s : ι.Sim κ) (n : IsNearMatrix θ θ') (x : ∀ j, L.T ι j) :
    (L.U κ).cls (fun j => L.mp (θ j) (x j)) ≤ (L.U κ).cls fun j => L.mp (θ' j) (x j) :=
  (L.U κ).cls_le_cls.2 (squeeze_zero (fun _ => ValLat.rel_nonneg _ _) (fun j => by
    have : (card (rp j).B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    rw [ValLat.rel_eq_sup, L.val_e, L.val_e, L.e_sup, L.e_mp, L.e_mp, ← mul_sub]
    refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 ((rp j).subobject_length_map_sup_le_add_rank_sub _ _ _)) (weightAux _).2.le).trans_eq ?_
    simp only [weightAux, card_prod, Nat.cast_mul]; field_simp) (s.symm.isNegligibleSize n))
theorem ui {z} (h : Tight W (ι := ι) z) : Fil.UniformlySquareIntegrable b.U fun j => (L.dsV ι j).fil (FamT.toFil _ (z j)) := by
  refine Fil.UniformlySquareIntegrable.of_law (x := fun j => FamT.toFil (weightAux (ι.ι j)) (z j)) (fun ε e => (h ε e).imp fun c a => a.mono fun j a => ?_)
    (.of_forall fun _ => Fil.law_mapVal _ _ _ _)
  rw [← toFiltration_clip]; exact dist_toFil_le a
theorem coneMap_partition_of_tight {z} {z' : ∀ j, κ.ι j → (W j).M.F} (h : Tight W (ι := ι) z) (f : ∀ j, LengthPreservingMonotoneMap (L.T ι j) (L.T κ j))
    (e : ∀ j c, L.e ((f j).f ((L.dsV ι j).f fun a => (z j a).step c)) = HarderNarasimhan.directSumSub fun p => (z' j p.1).step c) :
    (um (L.U ι) (L.U κ) f).fil (L.par z) = L.par z' :=
  (ultraproductMap_lim (L.U ι) (L.U κ) f (L.ui h)).2.trans (congrArg (L.U κ).lim (funext fun j => Fil.ext (funext fun c =>
    L.ext' ((e j c).trans (L.lattice_directSum_eq fun a => (z' j a).step c).symm))))
theorem near (t t' : Mat (fun _ => ℤ) ι ι) (z z' x) (h : Tight W z) (h' : Tight W z')
    (u : ∀ᶠ j in (b.U : Filter ℕ), IsUnit (intCastMatrix₂ (k j) (t j)) ∧ IsUnit (intCastMatrix₂ (k j) (t' j)))
    (d : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ c : ℝ,
      ValLat.d1 ((HarderNarasimhan.directSumSub fun a => (z j a).step c).comap (intCastMatrix₂ (F j) (t j)) : (W j).M.Sub (ι.ι j))
        ((HarderNarasimhan.directSumSub fun a => (z' j a).step c).comap (intCastMatrix₂ (F j) (t' j))) ≤ ε * card (ι.ι j))
    (e : L.op (fun j => intCastMatrix₂ (k j) (t j)) x = L.par z) : L.op (fun j => intCastMatrix₂ (k j) (t' j)) x = L.par z' := by
  have key : ∀ (t : Mat (fun _ => ℤ) ι ι) (z : ∀ j, ι.ι j → (W j).M.F) (u : ∀ᶠ j in (b.U : Filter ℕ), IsUnit (intCastMatrix₂ (k j) (t j))) (c : ℝ),
      ∃ y : ∀ j, L.T ι j, (∀ j, L.e (y j) = Sub.pi fun _ => (HarderNarasimhan.directSumSub fun a => (z j a).step c).comap (intCastMatrix₂ (F j) (t j))) ∧
        (L.opV _ (IsQuasiIsomorphism₂.unit u)).f ((L.U ι).cls y) = (L.U ι).cls fun j => (L.dsV ι j).f fun a => (z j a).step c := by
    intro t z u c
    choose y hy using fun j => L.lift (((rp j).stable_directSum fun a => (z j a).step c).comap (intCastMatrix₂ (k j) (t j)))
    refine ⟨y, fun j => (hy j).trans (Sub.ext fun v => ?_), (L.op_cls _ _ _).trans ((L.U ι).cls_congr (u.mono fun j a => L.ext' ?_))⟩
    · simp only [Sub.mem_comap, Sub.mem_pi, mem_subobjectDirectSum_iff, act_apply, FieldMatrixRepresentation.m_cast, Fintype.sum_prod_type, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Prod.forall]
      exact forall_comm
    · obtain ⟨s, hs⟩ := a.exists_right_inv
      rw [L.e_mp, hy, L.lattice_directSum_eq, Sub.map_comap, inf_eq_right]
      refine le_top.trans ?_
      rw [← (rp j).map_one ⊤, ← hs, ← (rp j).map_map]
      exact Sub.map_mono _ (le_top.trans_eq (by rw [(rp j).map_map, hs, (rp j).map_one]))
  choose y a₁ a₂ using key t z (u.mono fun _ a => a.1)
  choose y' c₁ c₂ using key t' z' (u.mono fun _ a => a.2)
  have q : ∀ c, (L.U ι).cls (y c) = (L.U ι).cls (y' c) := fun c => ValLat.eq_of_d1 (le_antisymm (le_of_forall_pos_le_add fun ε p =>
    le_of_tendsto ((L.U ι).tendsto_d1 _ _) ((d ε p).mono fun j l => by
      rw [ValLat.d1, L.val_e, L.val_e, L.e_sup, L.e_inf, a₁, c₁, ← Sub.pi_sup, ← Sub.pi_inf, length_pi₂, length_pi₂, ← mul_sub,
        ← Finset.sum_sub_distrib, zero_add, inv_mul_le_iff₀ (Nat.cast_pos.2 card_pos)]
      refine (Finset.sum_le_sum fun _ _ => l c).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_prod, Nat.cast_mul]; ring)) (ValLat.d1_nonneg _ _))
  have an : Antitone fun c => (L.U ι).cls (y c) := fun c c' l => L.cls_le (.of_forall fun j => by
    rw [a₁, a₁]; exact Sub.pi_mono fun _ => Sub.comap_mono _ (subobjectDirectSum_mono fun a => (z j a).anti l))
  rw [L.op_eq (IsQuasiIsomorphism₂.unit (u.mono fun _ a => a.1))] at e
  rw [L.op_eq (IsQuasiIsomorphism₂.unit (u.mono fun _ a => a.2))]
  refine Fil.ext (funext fun c => ?_)
  have s : x.step c = ⨅ c' ∈ Set.Iio c, (L.U ι).cls (y c') := inj_of_inf (L.op_inf _ _) (by
    rw [map_biInf (OrderHom.monotone _) (LengthPreservingMonotoneMap.hv _) an, ← LengthPreservingMonotoneMap.fil_step, e, par, (L.U ι).lim_step (L.ui h)]
    simp only [a₂]; rfl)
  rw [LengthPreservingMonotoneMap.fil_step, s, map_biInf (OrderHom.monotone _) (LengthPreservingMonotoneMap.hv _) an, par, (L.U ι).lim_step (L.ui h')]
  simp only [q, c₂]; rfl
end StableSubobjectLattices

end PeriodBoundConeSystems
