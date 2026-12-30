import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeRankDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.IdelicWeights
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.Embeddings
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open Polynomial Topology Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
open RatioDeterminant ArtinAllFields.Cx.Lc
open ArtinSoluble (Place)
variable {p N : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
  {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Num F) {S : F.Lev}

theorem IdelicClassicalWeight.not_unit : ¬ IsUnit (p : O) := fun u => by
  refine Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (M := O) (IsLocalRing.maximalIdeal_le_jacobson (R := ℤ_[p]) _) (top_unique fun x _ => ?_).symm
  obtain ⟨y, rfl⟩ := u.dvd (a := x)
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
  exact Submodule.smul_mem_smul PadicInt.p_nonunit trivial

theorem IdelicClassicalWeight.eq_one (k : ℕ) : ∀ x : O, 0 < k → x ^ k = 1 → (p : O) ^ 2 ∣ x - 1 → x = 1 := by
  induction k using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul l k pr ih =>
    intro x pos e h
    have dv (i) := h.trans (sub_one_dvd_pow_sub_one x i)
    replace e := ih (x ^ l) (Nat.pos_of_mul_pos_left pos) (by rwa [← pow_mul]) (dv l)
    rw [← sub_eq_zero, ← geom_sum_mul, mul_eq_zero, sub_eq_zero] at e
    refine e.resolve_left fun e => IdelicClassicalWeight.not_unit (p := p) (O := O) ?_
    have : (p : O) ^ 2 ∣ l := by simpa [e] using Finset.dvd_sum (s := .range l) fun i _ => dv i
    by_cases c : p = l
    · rw [← c] at this
      exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 hp.out.ne_zero)).1 (by simpa [sq] using this))
    · exact ((Nat.coprime_primes hp.out pr).2 c).cast.isUnit_of_dvd ((dvd_pow_self _ two_ne_zero).trans this)

variable (p O) in
include hp in
theorem IdelicClassicalWeight.exists_order : ∃ n : ℕ, NeZero n ∧ ∀ x : Oˣ, IsOfFinOrder x → x ^ n = 1 := by
  have := GaloisLifts.Classicality₂.ClassicalControl.finite_mod (p := p) (O := O)
  obtain ⟨n, pos, h⟩ : ∃ n > 0, ∀ x : (O ⧸ Ideal.span {(p : O)})ˣ, x ^ n = 1 := ⟨_, Nat.card_pos, fun _ => pow_card_eq_one'⟩
  refine ⟨n * p, ⟨mul_ne_zero pos.ne' hp.out.ne_zero⟩, fun x f => ?_⟩
  obtain ⟨k, pos, e⟩ := (f.pow (n := n * p)).exists_pow_eq_one
  have : (p : O) ∣ x.1 ^ n - 1 := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg Units.val (h (x.map (Ideal.Quotient.mk _).toMonoidHom))))
  exact Units.ext (IdelicClassicalWeight.eq_one (p := p) k _ pos (congrArg Units.val e) (by simpa [pow_mul] using dvd_sub_pow_of_dvd_sub this 1))

theorem IdelicClassicalWeight.near_pow {K : Type} [Field K] [NumberField K] (v : Pl K) (n : ℕ) [NeZero n] : ∀ᶠ u : (AdelicSymplecticBasics.Fv K v)ˣ in 𝓝 1, ∃ y : (AdelicSymplecticBasics.Fv K v)ˣ, y ^ n = u ∧ ‖y.1‖ = 1 := by
  have c : Continuous (Top.idele v) := Continuous.of_coeHom_comp <| by
    simp only [MonoidHom.coe_comp, Function.comp_def, Units.coeHom_apply, Top.PrincipalSeries₂.val_idele]
    exact (AutomorphicRepresentationsGL.continuous_update_finiteAdele v (a := 1) (by first | exact one_mem _ | exact fun _ => one_mem _)).comp Units.continuous_val
  filter_upwards [(c.tendsto' 1 1 (map_one _)).eventually (FixedFieldPlaces.pows_nhds (Set.finite_singleton v) n),
    ((IsUltrametricDist.isOpen_sphere (0 : AdelicSymplecticBasics.Fv K v) one_ne_zero).preimage Units.continuous_val).mem_nhds (x := 1) (by simp)] with u ⟨y, e⟩ b
  replace e := congrArg (Top.PrincipalSeries₂.cu v) e
  rw [map_pow, Top.PrincipalSeries₂.unitComponent_part, if_pos (Set.mem_singleton _), Top.PrincipalSeries₂.cu_idele_eq_self] at e
  refine ⟨_, e, (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).1 ?_⟩
  rw [← norm_pow, ← Units.val_pow_eq_pow_val, e]; exact mem_sphere_zero_iff_norm.1 b

theorem IdelicClassicalWeight.exists_inertia {v} (wd : v ∈ wild p 𝔫.fld) {a : (Af 𝔫.fld)ˣ} (at_ : part {v} a = a) (u : ‖(evU v a).1‖ = 1) :
    ∃ g : F.G, g.1 ∈ (pr 𝔫 v).place.I ∧ 𝔫.toH S a = S.loc (pr 𝔫 v).place g ∧ eps p .univ ℤ_[p] a = F.ε g := by
  obtain ⟨P, rfl⟩ := un_surjective 𝔫 v
  obtain ⟨w, r, -, I, -⟩ := ArtinSoluble.L.Op.CentralCharacterReciprocity.exists_W (K := 𝔫.fld) P (evU (un 𝔫 P) a)
  have l : lc 𝔫 S (part (wild p 𝔫.fld) a) = S.loc (.ofQ p P) (weil 𝔫 w) := by
    rw [← at_, part_part, Set.inter_singleton_of_mem wd, at_]
    exact 𝔫.lim_weil S (fun _ => P) (fun _ => w.1) _ fun _ => ⟨at_, w, rfl, congrArg Units.val r.symm⟩
  have ε := eps_eq 𝔫 (of_weil 𝔫 (S := Gal.wildLev F) (fun _ h => ⟨p, h⟩) ((𝔫.isLev _ 0).2 wd) r).2.2
  rw [at_] at ε
  let s : F.G := ⟨_, F.mover_mem (.ofQ p P)⟩
  rw [proj_unitOfPlace_eq_prime, ← F.mover_smul]
  exact ⟨s * weil 𝔫 w * s⁻¹, Place.conj_mem_I_smul.2 (Place.ofAbsGaloisRat_mem_I_ofQ.2 (I u)), l.trans (S.loc_smul s.2).symm, by rw [ε, map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩

theorem isLow_of_wt {y : Datum N O S} {k} (wt : y.HasWt k) {δ : Fin N → (Af 𝔫.fld)ˣ →* Oˣ} (hδ : δ = fun i => (y.δ i).comp (𝔫.toH S)) : ∃ m, IsLow (sd 𝔫) δ m (wild p 𝔫.fld) := by
  have dict (v) : (v ∈ wild p 𝔫.fld ↔ Gal.Wild (pr 𝔫 v)) ∧ (v ∈ (sd 𝔫).P ↔ (pr 𝔫 v).place ∈ E.P) := by
    have := 𝔫.stagePlace_wild (pr 𝔫 v) 0
    rw [pl_pr_eq_self] at this; exact ⟨this.1, this.2.1⟩
  refine ⟨fun v i => k (pr 𝔫 v) (if v ∈ (sd 𝔫).P then i.rev else i) + (i.rev : ℕ), ⟨(𝔫.isLev S 0).1.subset (𝔫.isLev S 0).2, le_rfl⟩, fun v wd i j l => ?_, fun v wd i => ?_⟩
  · cases N with | zero => exact i.elim0 | succ n =>
    revert i j
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    have a := wt.gap _ ((dict v).1.1 wd) _ _ i.castSucc_lt_succ
    have b := wt.gap _ ((dict v).1.1 wd) _ _ (Fin.rev_lt_rev.2 i.castSucc_lt_succ)
    simp only [Gal.up, decide_eq_true_eq, (dict v).2, Fin.val_rev, Fin.val_succ, Fin.val_castSucc] at a b ⊢
    split_ifs at a b ⊢ <;> omega
  obtain ⟨n, _, h⟩ := IdelicClassicalWeight.exists_order p O
  filter_upwards [IdelicClassicalWeight.near_pow v n]
  rintro _ ⟨u, rfl, u1⟩
  obtain ⟨g, I, l, ε⟩ := IdelicClassicalWeight.exists_inertia 𝔫 (S := S) wd (a := Top.idele v u) (by rw [Top.PrincipalSeries₂.part_idele, if_pos (Set.mem_singleton _)]) ((congrArg _ (Top.ev_idele_self v u)).trans u1)
  have e (i) : δ i (Top.idele v u) = y.δ i (S.loc (pr 𝔫 v).place g) := by rw [← l, hδ]; rfl
  rw [map_pow]
  apply h
  rw [unweightedCharacter, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.zpow_apply, e, sub_add_cancel_right, zpow_neg, ← div_eq_mul_inv]
  exact wt.eq _ ((dict v).1.1 wd) g I _ (by rw [← ε]; rfl) _

end ArtinAllFields.EF.Sh.PatchedCuspForms
