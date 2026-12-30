import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.RamifiedEulerPolynomial
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.TameLocalExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Cut
open Filter Topology Polynomial Ultra Fam
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {A : Type} [CommRing A] [IsLocalRing A]

open Classical in
theorem H_of_sum {π : Z.Form} (le : π.G ≤ B.E) {v t f} (fr : Z.IsFrob π.G v f) (ne : v.char ≠ p) (I : t ∈ v.I ⊓ π.G)
    (gen : ∀ (χ : GQ → ℂ_[p]) n, Z.IsChar (v.D ⊓ π.G) .univ χ → (∀ g ∈ v.I ⊓ π.G, χ g ^ p ^ n = 1) → χ t = 1 → ∀ g ∈ v.I ⊓ π.G, χ g = 1)
    {π' : Z.Form} (e : π'.G = π.G) {N n : ℕ} {γ : Fin N → _} (s : π'.IsSumAt B.ι v γ) (o : ∀ j, ∀ g ∈ v.I ⊓ π.G, γ j g ^ p ^ n = 1) :
    π'.H B.ι v = ∏ j, (1 - C (if γ j t = 1 then γ j f else 0) * X) := by
  obtain rfl : π'.N = N := by obtain ⟨-, -, -, e, -⟩ := s; exact Fin.equiv_iff_eq.1 ⟨e⟩
  obtain ⟨_, _, _, -, -, -, -, -, h⟩ := Partner.tame Z.Form.FC.llc Partner.locWell Partner.twEx p B.toZ IsIso.out π.K v t f le ne I fr gen
  rw [(h π' γ n e s (e ▸ o)).1, Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp

theorem eulerDvd {F : Z.Family B.toZ L A} {q : Marked p} (hq : q.IsDeep L) {δ : A} {P : A[X]} {n N : ℕ} (hδ : δ ^ p ^ n = 1) (s : Finset (Fin N))
    (h : ∀ x ∈ F.pts, ∃ v t f γ, IsSumLim B.ι L (F.π x) q v t f γ ∧ (∀ j ∈ s, HasLim (fun m => γ m j (t m)) (x δ)) ∧
      ∀ i, HasLim (fun m => (∏ j ∈ s, (1 - C (γ m j (f m)) * X)).coeff i) (x (P.coeff i))) :
    F.EulerDvd q.w ⟨q.τ, hq.isTau.1.2⟩ ⟨q.φ, hq.isFrob.1⟩ δ P := by
  classical
  intro x hx S η hS lc un eτ
  obtain ⟨v, t, f, γ, h, lτ, lφ⟩ := h x hx
  have hG := F.field x hx
  have : CompactSpace L.toSubgroup := isCompact_iff_compactSpace.1 L.isClosed.isCompact
  have := η.ker.quotient_finite_of_isOpen (lc.isOpen_fiber 1)
  obtain ⟨χ, fin, eχ⟩ : ∃ χ : Ch L, IsOfFinOrder χ ∧ ∀ g, algebraMap ℂ_[p] _ (χ g) = η g := by
    have pw (g) : η g ^ η.ker.index = 1 := (map_pow ..).symm.trans (η.ker.pow_index_mem g)
    have pos := η.ker.index_ne_zero_of_finite.bot_lt
    choose a e using fun g => NormRelations.root_mem (algebraMap ℂ_[p] _) pos (pw g)
    have i := algebraMap_isometry ℂ_[p] (Ultra ℂ_[p])
    let a' : L.toSubgroup →* ℂ_[p] := ⟨⟨a, i.injective (by simp only [e, map_one])⟩, fun _ _ => i.injective (by simp only [e, map_mul])⟩
    refine ⟨⟨a'.toHomUnits, .of_coeHom_comp (i.comp_continuous_iff.1 (lc.continuous.congr fun g => (e g).symm))⟩,
      isOfFinOrder_iff_pow_eq_one.2 ⟨_, pos, DFunLike.ext _ _ fun g => Units.ext ?_⟩, e⟩
    rw [ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    exact i.injective ((map_pow _ (a g) _).trans (by rw [e, pw]; exact (map_one _).symm))
  have inj := (algebraMap ℂ_[p] (Ultra ℂ_[p])).injective
  obtain ⟨χ', l⟩ := exists_isLift B fin
  have sq : Z.IsFnSeq η χ' := fun s h => eχ _ ▸ hasLim_const_iff.2 (l.lim s h)
  obtain ⟨g, hg, et, ef⟩ := h.conj
  have cj {s y} (m : y ∈ L) (e : ofSeq p s = g * y * g⁻¹) : HasLim (fun m => χ' m (s m)) (η ⟨y, m⟩) := by
    have k : ofSeq p s ∈ L := e ▸ mul_mem (mul_mem hg m) (inv_mem hg)
    have := sq s k
    rwa [← eχ, show (⟨_, k⟩ : L.toSubgroup) = ⟨g, hg⟩ * ⟨y, m⟩ * ⟨g, hg⟩⁻¹ from Subtype.ext e, map_mul χ, map_mul χ, map_inv χ,
      mul_inv_cancel_comm, eχ] at this
  have ord : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (v m).I ⊓ (F.π x m).G, χ' m g ^ p ^ n = 1 := Z.los_eventually_forall fun s k => by
    have m := (hG s).2 (k.mono fun _ => And.right)
    have := Lead.kills_inertia (χ ^ p ^ n) hq (Units.ext (inj (by
      simpa [mul_pow, ← map_pow x, hδ, eχ] using congrArg (· ^ p ^ n) eτ))) h.prime ⟨_, m⟩ (Z.ofSeq_mem_I (k.mono fun _ => And.left))
    exact (l.eventually_eq fin s m).mono fun _ e => by rw [e]; simpa using congrArg Units.val this
  have np : Place.ofSeq p v ∉ pPlaces p := h.prime.elim fun _ e => e.2 ▸ mt Place.smul_mem_pPlaces.1 hq.moving.not_mem_pPlaces
  have tau := h.isTau hq.1
  have le : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (F.π x m).G, g ∈ B.E := Z.los_eventually_forall fun s k => (Z.toGQ_ofSeq_mem_iff_eventually _ s).1 (F.le_E _ ((hG s).2 k))
  have tw : ∀ᶠ m in NatHyperfilter, (twist B (F.π x m) (χ' m)).IsSumAt B.ι (v m) fun j => γ m j * χ' m := by
    filter_upwards [h.sum, le, FamilyFunctionalEquation.char_ne np, l.alg _ hG] with m s le ne wt
    exact ((Partner.locEx p B.toZ IsIso.out _ _ le ne).1 _ _ (Aut.isTwist wt)).1 _ _ s.2.2.1
  obtain ⟨Q, bd, lim⟩ := exists_cofactor sᶜ (P := fun m => (∏ j ∈ s, (1 - C (γ m j (f m)) * X)).comp (C (χ' m (f m)) * X))
    (P₀ := (P.map x).comp (C (η ⟨q.φ, hq.isFrob.1⟩) * X))
    (fun i => by simp only [comp_C_mul_X_coeff, coeff_map]; exact (lφ i).mul ((cj _ ef).pow i))
    (fun m j => if (γ m j * χ' m) (t m) = 1 then (γ m j * χ' m) (f m) else 0) fun j => by
      filter_upwards [tw, h.sum, l.alg _ hG] with m s ⟨_, ⟨a, φ, f1, f2⟩, _⟩ wt
      split_ifs
      · exact (FamilyFunctionalEquation.norm_char ((v m).isClosed_D.inter (IntermediateField.fixingSubgroup_isClosed _)) (s.1 j)
          ⟨((v m).D.mul_mem_cancel_left (inv_mem (pow_mem f1.mem_D _))).1 ((v m).I_le_D f2), (Aut.isTwist wt).field.ge a⟩).le
      · simp
  obtain ⟨S', hS'⟩ := hG.exists_setSeq hS.1
  refine ⟨S', χ', fun m => twist B (F.π x m) (χ' m), v, Q, hS', sq, ?_, h.prime, bd, fun i => (lim i).congr ?_⟩
  · filter_upwards [l.isChar hG hS' hS.2 fun w a g b => Units.ext (inj (by rw [eχ, un w a g b]; simp)), l.alg _ hG, le, F.rank x hx] with m a wt le r
    exact ⟨a, Aut.isTwist wt, (twist_N le wt).trans r⟩
  have near (j) (hj : j ∈ s) : ∀ᶠ m in NatHyperfilter, ‖(γ m j * χ' m) (t m) - 1‖ < (p : ℝ)⁻¹ :=
    (((lτ j hj).mul (cj hq.isTau.1.2 et)).sub .one).tendsto_norm.eventually_lt_const (by rw [eτ]; simp [hp.1.pos])
  filter_upwards [tw, h.sum, l.alg _ hG, le, FamilyFunctionalEquation.char_ne np, FamilyFunctionalEquation.generates np hG tau, (hG t).1 tau.1.2, ord, s.eventually_all.2 near]
    with m tw ⟨I, fr, _, k, o⟩ wt le ne gen mem ord near
  have o (j g) (h : g ∈ (v m).I ⊓ (F.π x m).G) : (γ m j * χ' m) g ^ p ^ (k + n) = 1 := by
    rw [Pi.mul_apply, mul_pow, pow_add, pow_mul, pow_mul', ord g h, o j g h, one_pow, one_pow, one_mul]
  rw [H_of_sum le fr ne ⟨I, mem⟩ (gen ne ⟨I, mem⟩) (Aut.isTwist wt).field tw o, ← s.prod_mul_prod_compl, Polynomial.prod_comp]
  refine congrArg (fun R : ℂ_[p][X] => (R * _).coeff i) (Finset.prod_congr rfl fun j hj => ?_)
  rw [if_pos (Pow.eq_one_of_pow (p := p) (NeZero.ne _) (near j hj) (o j _ ⟨I, mem⟩))]
  simp [mul_assoc]

end ArtinSoluble.L.Cut
