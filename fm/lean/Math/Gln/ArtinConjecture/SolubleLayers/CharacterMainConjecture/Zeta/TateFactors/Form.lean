import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Gamma
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Value
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.CompleteDiscreteValuationRing

noncomputable section
namespace ArtinSoluble.Z.Form.IsHecke
open C.Zeta.TateFactors
variable {π : Form} {η : AutomorphicRepresentationsGL.Hecke π.K} {k : (π.K →+* ℂ) → ℤ} (h : π.IsHecke η k)
include h

theorem gamma_eq (w : RamanujanSelberg.Pl π.K) : π.gamma w = ga η w := by
  have (a) (A : LocalCorrespondence.IsArt a) (V) (p : π.IsPar w V) (u) : LocalCorrespondence.LF.nrm π.x u • V.ρ u = (η.loc w (a (LocalCorrespondence.lf w) u) : ℂ) • 1 := by
    rw [(h.par A p).2, smul_smul, FC.unit_loc, (A _).2.1, ← Real.rpow_intCast, ← Complex.cpow_mul_ofReal_nonneg (by positivity),
      mul_left_comm, LocalCorrespondence.LF.nrm, Complex.ofReal_natCast, ← Complex.cpow_add _ _ (FC.q_ne _)]
    simp
  exact C.Zeta.TateFactors.gamma_eq h.rank (η.loc_cont w) fun a _ _ L V p => ⟨(h.par L.1 p).1, this a L.1 V p⟩

theorem eval_euler (w : RamanujanSelberg.Pl π.K) (s : ℂ) : (π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) = eu η w s := by
  rw [eu, sa_eq]
  split_ifs with u
  · simp [h.euler_unr u (SymplecticTransfer.norm_unif w), LocalCorrespondence.LF.q]
  · simp [h.euler_ram u]

theorem isBracket_eq (S T) : π.IsBracket S T = IsEntireLGammaQuotient η (π.pl '' S) (π.pl '' T) := by
  funext F
  simp only [IsBracket, h.gamma_eq, h.eval_euler, IsEntireLGammaQuotient, IsLGammaQuotientAt]

theorem bracket_eq (S T) : π.bracket S T = br η (π.pl '' S) (π.pl '' T) := congrArg Classical.epsilon (h.isBracket_eq S T)

end ArtinSoluble.Z.Form.IsHecke

namespace ArtinSoluble.C.Zeta.TateFactors
open Z Filter Topology NumberField
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {S I : Set QPlace} {χ : GQ → ℂ_[p]} {k : GQ → ℤ}
  {F : IntermediateField ℚ Qb} [NumberField F] {η : AutomorphicRepresentationsGL.Hecke F} {π : Form}

def per (t : Typ B) (G : Subgroup GQ) (k : GQ → ℤ) : ℂ_[p] :=
  ∏ᶠ (σ : GQ ⧸ G) (_ : σ.out ∈ t.Φ), ((k σ.out - 1).toNat.factorial : ℂ_[p]) * t.Ω σ.out ^ (-k σ.out) *
    (B.ι (2 * Real.pi * Complex.I) / t.Ω σ.out) ^ (-k (Qb.conj * σ.out))

omit [NumberField F] in
theorem field_eq (e : π.G = grp F) : π.K = F :=
  (InfiniteGalois.fixedField_fixingSubgroup _).symm.trans ((congrArg _ e).trans (InfiniteGalois.fixedField_fixingSubgroup _))

theorem exists_hecke (a : IsAlg B (grp F) χ k) :
    ∃ (η : AutomorphicRepresentationsGL.Hecke F) (κ : _), IsPadicAvatar₂ B.ι η χ ∧ LocalCoefficients.Alg η (-κ) ∧ ∀ g, κ (emb F g) = k g := by
  obtain ⟨π, e, a, w⟩ := a
  obtain rfl := field_eq e
  obtain ⟨η, κ, h, v⟩ := a.exists_hecke
  exact ⟨η, κ, v, h.alg, fun g => Finset.singleton_injective ((h.weights _).symm.trans (w g))⟩

theorem Val_eq (a : IsAlg B (grp F) χ k) (v : IsPadicAvatar₂ B.ι η χ) (e : π.G = grp F) (b : π.IsPadicAvatar B.ι χ) :
    π.Val B.ι t.Φ t.Ω S I = per t (grp F) k * B.ι (br η (pl F '' S) (pl F '' I) 0) := by
  obtain rfl := field_eq e
  obtain ⟨η', κ, h, v'⟩ := b.exists_hecke
  obtain rfl := v.unique v'
  obtain rfl := a.unique ⟨π, rfl, b, fun g => h.weights _⟩
  simp only [Form.Val, Form.Per, Form.wt, h.weights, h.bracket_eq, Finset.prod_singleton]
  rfl

theorem val_eq (a : IsAlg B (grp F) χ k) (v : IsPadicAvatar₂ B.ι η χ) :
    t.val (grp F) S I χ = per t (grp F) k * B.ι (br η (pl F '' S) (pl F '' I) 0) := by
  obtain ⟨π, e, b, -⟩ := id a
  obtain ⟨π', e, b, q⟩ := Classical.epsilon_spec (p := fun z => ∃ π : Form, π.G = grp F ∧ π.IsPadicAvatar B.ι χ ∧
    z = π.Val B.ι t.Φ t.Ω S I) ⟨_, π, e, b, rfl⟩
  exact q.trans (Val_eq a v e b)

omit [NumberField F] in
theorem conj_emb (g : GQ) : ComplexEmbedding.conjugate (emb F g) = emb F (Qb.conj * g) :=
  RingHom.ext fun _ => (Qb.toComplex_conj _).symm

theorem exists_gen (h : t.Good) (a : IsAlg B (grp F) χ k) (c : t.Crit k) (v : IsPadicAvatar₂ B.ι η χ) : ∃ x, Gen η x := by
  obtain ⟨η', κ, v', al, e⟩ := exists_hecke a
  obtain rfl := v.unique v'
  refine ⟨_, (Form.isHecke_ofHecke al).norm, ne_abs al fun τ q => ?_⟩
  obtain ⟨g, rfl⟩ := emb_onto F τ
  have q : k g = k (Qb.conj * g) := by rw [← e, ← e, ← conj_emb]; exact neg_injective q
  simpa only [← c _, q, iff_not_self] using h.conj_mem g

theorem frobeniusValue_pow (n : ℕ) (v) : fr (η.pow n) v = fr η v ^ n := by simp [fr, loc_pow]

variable {d : ℕ} {σ : Fin d → GQ} (h : t.Good) (le : grp F ≤ t.k) (e : t.IsEnum (grp F) σ)
include h le e

theorem norm_sq (x : F) : ‖∏ i, emb F (σ i) x‖ ^ 2 = |Algebra.norm ℚ x| := by
  have : (Algebra.norm ℚ x : ℂ) = ∏ τ : F →+* ℂ, τ x := (Algebra.norm_eq_prod_embeddings ℚ ℂ x).trans
    (Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ fun _ => rfl).symm
  rw [← (h.bijective F le e).prod_comp, Fintype.prod_sum_type] at this
  simpa [sq] using congrArg norm this.symm

omit [NumberField F] in
theorem per_eta (n : ℕ) : per t (grp F) ((n : ℤ) • t.Φ.indicator 1) = ((n - 1).factorial : ℂ_[p]) ^ d / (∏ i, t.Ω (σ i)) ^ n := by
  have out (i) : (σ i : GQ ⧸ grp F).out ∈ t.Φ ∧ t.Ω (σ i : GQ ⧸ grp F).out = t.Ω (σ i) := by
    obtain ⟨g, q⟩ := QuotientGroup.mk_out_eq_mul (grp F) (σ i)
    exact q ▸ ⟨(h.mul_mem _ _ (le g.2)).2 (e.mem i), h.Ω_mul _ _ (le g.2)⟩
  refine (finprod_mem_eq_of_bijOn (s := .univ) (t := {c : GQ ⧸ grp F | c.out ∈ t.Φ})
    (f := fun i => ((n - 1).factorial : ℂ_[p]) / t.Ω (σ i) ^ n) (fun i => (σ i : GQ ⧸ grp F))
    ⟨fun i _ => (out i).1, fun i _ j _ q => Sum.inl_injective ((h.bijective_mk le e).1 q), fun c m => ?_⟩ fun i _ => ?_).symm.trans ?_
  · obtain ⟨i, q, -⟩ := e.bij _ m
    exact ⟨i, trivial, (QuotientGroup.eq.2 q).trans c.out_eq'⟩
  · simp [out i, h.conj_mem, div_eq_mul_inv]
  · simp [finprod_eq_prod_of_fintype, Finset.prod_pow]

theorem prod_eta {κ} (aη : LocalCoefficients.Alg η (-κ)) (eη : ∀ g, κ (emb F g) = t.Φ.indicator 1 g) (n : ℕ) (u : ∀ v, (η.pow n).Unr v) (x : Fˣ) :
    (∏ᶠ v, fr (η.pow n) v ^ ord v x.1 : ℂˣ) * (∏ i, emb F (σ i) x) ^ n = 1 := by
  have := h.isTotallyComplex F le
  have al : LocalCoefficients.Alg (η.pow n) fun τ => -(κ τ * n) := fun y p q => by
    show η.χ y ^ (n : ℤ) = _
    simp [aη y p q, zpow_mul, Finset.prod_pow]
  rw [prod_fr al u, ← (h.bijective F le e).prod_comp, Fintype.prod_sum_type]
  simp [conj_emb, eη, e.mem, h.conj_mem, Finset.prod_pow, Finset.prod_eq_zero_iff]

theorem valSeq_eq (hS : IsLev p (grp F) S) (hχ : Z.IsChar (grp F) S χ) (a : IsAlg B (grp F) χ 0)
    {A : Type} [CommGroup A] [Finite A] (r : Ray (pl F '' S) A) (f : A →* ℂ)
    (frob : ∀ v ∉ S, ∃ φ, Z.IsFrob (grp F) v φ ∧ χ φ = B.ι (f (r.frob (pl F v)))) {R} (hR : IsClasses (pl F '' t.conn) R)
    (vη : IsPadicAvatar₂ B.ι η t.eta) {κ} (aη : LocalCoefficients.Alg η (-κ)) (eη : ∀ g, κ (emb F g) = t.Φ.indicator 1 g) {j : ℕ}
    (u : ∀ v, (η.pow j.factorial).Unr v) (j3 : 3 ≤ j) :
    ∑ a ∈ R, B.ι (a.prod fun v n => (fr η v : ℂ) ^ n) ^ j.factorial * heckeSeq F t σ (r.test _ f a) j = t.valSeq (grp F) S χ j := by
  have := h.isTotallyComplex F le
  have b := h.isEta.alg.res le F.fixingSubgroup_isOpen
  have conn : t.conn = B.inducedPlace '' t.Φ := B.placesOf_eq _
  have prod := prod_eta h le e aη eη
  obtain ⟨μ, κ₀, vμ, aμ, eμ⟩ := exists_hecke a
  obtain rfl : κ₀ = 0 := funext ((emb_onto F).forall.2 eμ)
  have c := a.mul (b.zpow j.factorial)
  have v : IsPadicAvatar₂ B.ι (μ.hmul (η.pow j.factorial)) _ := vμ.mul (vη.zpow j.factorial)
  rw [zpow_natCast] at c v
  rw [zero_add] at c
  have j3 := j3.trans j.self_le_factorial
  obtain ⟨x, g⟩ := exists_gen h c (fun g => by by_cases m : g ∈ t.Φ <;> simp [m]; omega) v
  have out : ∀ v ∉ pl F '' S, μ.Unr v ∧ fr μ v = f (r.frob v) := (place_surjective_of_field F).forall.2 fun v n => by
    have n : v ∉ S := fun m => n ⟨v, m, rfl⟩
    have ne := mt (hS.above v) n
    have u := (vμ.unr_iff ne).2 (hχ.unr v n)
    obtain ⟨φ, p, q⟩ := frob v n
    exact ⟨u, B.ι.injective ((vμ.frob ne u p (SymplecticTransfer.norm_unif _)).symm.trans q)⟩
  have key := congrArg B.ι <| bracket_zero_eq_sum_hecke₂ r f (finite_place_image F hS.finite) aμ out
    (Set.image_mono (by rw [conn]; rintro _ ⟨g, -, rfl⟩; exact hS.above _ (by simp))) j3 (emb F ∘ σ) (norm_sq h le e) u (prod _ u) g hR
  rw [map_mul, map_pow, map_natCast, map_sum] at key
  rw [Typ.valSeq, val_eq c v, per_eta h le e, div_mul_eq_mul_div, key, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [heckeSeq, map_mul, mul_div_assoc, ← map_pow, Finsupp.prod, ← Finset.prod_pow]
  refine congrArg (B.ι · * _) (Finset.prod_congr rfl fun v _ => ?_)
  simpa [frobeniusValue_pow] using zpow_comm (fr η v : ℂ) (a v) j.factorial

theorem tendsto_valSeq (hS : IsLev p (grp F) S) (hχ : Z.IsChar (grp F) S χ) (a : IsAlg B (grp F) χ 0)
    {A : Type} [CommGroup A] [Finite A] (r : Ray (pl F '' S) A) (f : A →* ℂ)
    (frob : ∀ v ∉ S, ∃ φ, Z.IsFrob (grp F) v φ ∧ χ φ = B.ι (f (r.frob (pl F v)))) {R} (hR : IsClasses (pl F '' t.conn) R)
    {z : (Pl F →₀ ℤ) → ℂ_[p]} (hz : ∀ a ∈ R, Tendsto (heckeSeq F t σ (r.test _ f a)) atTop (𝓝 (z a))) :
    Tendsto (t.valSeq (grp F) S χ) atTop (𝓝 (∑ a ∈ R, z a)) := by
  have b := h.isEta.alg.res le F.fixingSubgroup_isOpen
  obtain ⟨η, κ, vη, aη, eη⟩ := exists_hecke b
  have conn : t.conn = B.inducedPlace '' t.Φ := B.placesOf_eq _
  have unit (v) (hv : v ∉ pl F '' t.conn) : ‖B.ι (fr η v)‖ = 1 := by
    obtain ⟨j, u⟩ := (unr_pow η).exists
    obtain ⟨n, x, n0, dv, -⟩ := HeckeSeries₂.exists_pow v
    have one (i) : ‖B.ι (emb F (σ i) x)‖ = 1 := by
      have ne : pl F (B.inducedPlace (σ i)) ≠ v := fun q => hv ⟨_, conn ▸ ⟨_, e.mem i, rfl⟩, q⟩
      have := (HeckeSeries₂.ord_eq_zero (pl F (B.inducedPlace (σ i))) x.ne_zero).1 (by rw [← HeckeSeries₂.divisor_apply_eq_ord, dv]; simp [ne])
      exact le_antisymm (by simpa [this] using norm_emb_le_iff (B := B) F (σ i) x 1)
        (by simpa [this] using norm_emb_le_iff (B := B) F (σ i) 1 x)
    have := prod_eta h le e aη eη _ u x
    simp_rw [← HeckeSeries₂.divisor_apply_eq_ord, dv] at this
    rw [finprod_eq_single _ v fun w n => by simp [n]] at this
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero j.factorial_ne_zero n0)).1 ?_
    simpa [one, frobeniusValue_pow, pow_mul] using congrArg (‖B.ι ·‖) this
  have lim (a) (m : a ∈ R) : Tendsto (fun j : ℕ => B.ι (a.prod fun v n => (fr η v : ℂ) ^ n) ^ j.factorial *
      heckeSeq F t σ (r.test _ f a) j) atTop (𝓝 (z a)) := by
    rw [← one_mul (z a)]
    refine (Rec.LF.tendsto_pow_factorial ?_).mul (hz a m)
    rw [Finsupp.prod, map_prod, norm_prod]
    exact Finset.prod_eq_one fun v k => by simp [unit v (mt (hR.prime a m v) (Finsupp.mem_support_iff.1 k))]
  refine (tendsto_finset_sum R lim).congr' ?_
  filter_upwards [unr_pow η, eventually_ge_atTop 3] with j u j3
  exact valSeq_eq h le e hS hχ a r f frob hR vη aη eη u j3

end ArtinSoluble.C.Zeta.TateFactors
