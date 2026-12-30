import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalAdjugate
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.Main
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open IsLocalRing EisensteinContinuation₃
open LocalRingUniversalProperty (IsGerm sat_iff)
open scoped Matrix
variable {R X A K k ι U : Type} [CommRing R] [CommRing X] [CommRing A] [Field K] [Field k] [Fintype ι] [DecidableEq ι] {I J 𝔭 𝔮 : Ideal R} {φ : R →+* A}

theorem germ_loc (g : IsGerm J 𝔭 φ) : ∃ (_ : Algebra (R ⧸ J) A) (M : Submonoid (R ⧸ J)), IsLocalization M A ∧ ∀ r, algebraMap _ A (Ideal.Quotient.mk J r) = φ r := by
  have := g.1
  let a := (Ideal.Quotient.lift J φ fun _ => g.zero).toAlgebra
  refine ⟨a, 𝔭.primeCompl.map (Ideal.Quotient.mk J), (isLocalization_iff _ _).2 ⟨?_, fun x => ?_, fun {x y} e => ?_⟩, fun _ => rfl⟩
  · rintro ⟨_, r, m, rfl⟩; exact g.unit.2 m
  · obtain ⟨r, u, m, e⟩ := g.surj x
    exact ⟨⟨Ideal.Quotient.mk J r, _, u, m, rfl⟩, (mul_comm _ _).trans e⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨u, m, h⟩ := (sat_iff g.1).1 (g.ker.1 ((map_sub φ x y).trans (sub_eq_zero.2 e)))
    exact ⟨⟨_, u, m, rfl⟩, Ideal.Quotient.eq.2 (mul_sub u x y ▸ h)⟩

theorem germ_height (g : IsGerm J 𝔭 φ) (q : 𝔮.IsPrime) (l : J ≤ 𝔮) (l' : 𝔮 ≤ 𝔭) : (𝔮.map φ).height = codim J 𝔮 := by
  obtain ⟨_, M, _, e⟩ := germ_loc g
  rw [← IsLocalization.height_comap M]
  refine congrArg Ideal.height (Ideal.ext (Ideal.Quotient.mk_surjective.forall.2 fun r => ?_))
  rw [Ideal.mem_comap, e, g.mem_prime q l l', Ideal.mem_quotient_iff_mem l]

theorem codim_add (r : RegAt J 𝔭) (q : 𝔮.IsPrime) (l : J ≤ 𝔮) (l' : 𝔮 ≤ 𝔭) : codim J 𝔮 + codim 𝔮 𝔭 = codim J 𝔭 := by
  obtain ⟨A, _, _, _, φ, g⟩ := LocalRingUniversalProperty.exists_germ r
  have := g.isPrime q l l'; have := g.isPrime g.1 g.le le_rfl; have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ A
  rw [← germ_height g q l l', ← germ_height g g.1 g.le le_rfl, ← germ_height (g.quot l) g.1 l' le_rfl, ← Ideal.map_map]
  exact IsCM.height_add_height (Ideal.map_mono l')

theorem germ_der (g : IsGerm J 𝔭 φ) (d : R →+ A) (mul : ∀ x y, d (x * y) = φ x * d y + φ y * d x) (z : ∀ r ∈ J, d r = 0) :
    ∃ D : Derivation ℤ A A, ∀ r, D (φ r) = d r := by
  obtain ⟨_, M, _, e⟩ := germ_loc g
  obtain ⟨f, hf⟩ : ∃ f : R →+* DualNumber A, ∀ r, f r = .inl (φ r) + .inr (d r) := ⟨.mk' ⟨⟨fun r => .inl (φ r) + .inr (d r), by
    simp [show d 1 = 0 by simpa using mul 1 1]⟩, fun x y => by ext <;> simp [mul, mul_comm (φ y)]⟩ fun _ _ => by ext <;> simp, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : A →+* DualNumber A, ∀ r, F (φ r) = f r :=
    ⟨IsLocalization.lift (M := M) (g := Ideal.Quotient.lift J f fun r m => by simp [hf, z r m, g.zero m]) fun y => by
      obtain ⟨r, h⟩ := Ideal.Quotient.mk_surjective y.1
      simpa [← h, e, hf, TrivSqZeroExt.isUnit_iff_isUnit_fst] using IsLocalization.map_units A y, fun r => by rw [← e, IsLocalization.lift_eq]; rfl⟩
  have fst : ∀ x, (F x).fst = x := RingHom.congr_fun (IsLocalization.ringHom_ext M (j := (TrivSqZeroExt.fstHom A A A).toRingHom.comp F) (k := .id A)
    (by ext; simp [e, hF, hf]))
  exact ⟨.mk' (AddMonoidHom.mk' (fun x => (F x).snd) (by simp)).toIntLinearMap fun x y => show (F (x * y)).snd = x * (F y).snd + y * (F x).snd by simp [fst, mul_comm y],
    fun r => show (F _).snd = _ by simp [hF, hf]⟩

variable {der : U → Derivation ℤ X X} {B B' : Matrix ι ι X} {z : X →+* K}

theorem versal_germ (v : Versal z der B B') {π : R →+* X} (su : Function.Surjective π) (ker : RingHom.ker π ≤ J) (r : RegAt J 𝔭) (le : ∀ r ∈ 𝔭, z (π r) = 0)
    {s : Set R} (gen : J = .span s) (hd : ∀ a, ∀ r ∈ s, der a (π r) = 0) : ∃ (A : Type) (_ : CommRing A) (_ : IsRegularLocalRing A) (f : X →+* A)
      (d : U → Derivation ℤ A A), IsGerm J 𝔭 (f.comp π) ∧ Versal (residue A) d (B.map f) (B'.map f) := by
  obtain ⟨A, _, reg, _, φ, g⟩ := LocalRingUniversalProperty.exists_germ r
  obtain ⟨f, rfl⟩ : ∃ f : X →+* A, f.comp π = φ := ⟨π.liftOfSurjective su ⟨φ, fun _ m => g.zero (ker m)⟩, π.liftOfRightInverse_comp _ _ _⟩
  have ex (a) : ∃ D : Derivation ℤ A A, ∀ x, D (f x) = f (der a x) := by
    refine (germ_der g (.mk' (fun r => f (der a (π r))) (by simp)) (by simp) fun r m => ?_).imp fun _ => su.forall.2
    subst gen
    change f _ = 0
    induction m using Submodule.span_induction with
    | mem r m => rw [hd a r m, map_zero]
    | zero => simp
    | add _ _ _ _ h k => simp [h, k]
    | smul _ x m h => simp [h, show f (π x) = 0 from g.zero m]
  choose d e using ex
  replace e (a) (B : Matrix ι ι X) : (B.map f).map (d a) = (B.map (der a)).map f := Matrix.ext fun _ _ => e a _
  refine ⟨A, _, reg, f, d, g, ?_⟩
  simp only [Versal, e]
  exact v.of_ker_le ((residue A).comp f) (su.forall.2 fun r m => le r (not_not.1 (mt g.unit.2 ((residue_eq_zero_iff _).1 m))))

theorem map_adj (f : X →+* A) : B.adjugate.map f = (B.map f).adjugate := f.map_adjugate B

theorem versal_minor (v : Versal z der B B') (h : z B.det = 0) (h' : z (B.adjugate * B').trace = 0) (r : (B.map z).rank + 1 = Fintype.card ι) :
    ∃ a b, z (der a B.det) * z (der b (B.adjugate * B').trace) ≠ z (der b B.det) * z (der a (B.adjugate * B').trace) := by
  have d : (B.map z).det = 0 := (z.map_det B).symm.trans h
  have n : (B.map z).adjugate ≠ 0 := by have := VersalCorank.rank_add_finrank_nul (B.map z); rw [Ne, VersalCorank.adj_zero_iff d]; omega
  obtain ⟨M, e1, e2, e3⟩ := VersalCorank.exists_adj B B'
  apply congrArg (·.map z) at e1; apply congrArg (·.map z) at e2
  simp only [Matrix.map_add _ z.map_add, Matrix.map_mul, Matrix.map_smul' _ _ _ z.map_mul, h', zero_smul, map_adj] at e1 e2
  have key (α β : K) (H : ∀ a, α * z (der a B.det) + β * z (der a (B.adjugate * B').trace) = 0) : β = 0 ∧ α = 0 := by
    have := v (α • (B.map z).adjugate + β • M.map z) (β • (B.map z).adjugate) (by simp [Matrix.adjugate_mul, d]) (by simp [Matrix.mul_adjugate, d])
      (by simp [add_mul, Matrix.adjugate_mul, d, ← smul_add, e1]) (by simp [mul_add, Matrix.mul_adjugate, d, ← smul_add, e2]) fun a => by
        rw [← H a, e3, ConeAux.der_det]
        simp [add_mul, AddMonoidHom.map_trace z, map_adj]; ring
    obtain rfl := (smul_eq_zero.1 this.2).resolve_right n
    simpa [n] using this.1
  by_contra! H
  have this (a) := (key (-z (der a (B.adjugate * B').trace)) (z (der a B.det)) fun b => by linear_combination H a b).1
  exact one_ne_zero (key 1 0 (by simpa)).2

theorem corank_le (f : X →+* k) (le : RingHom.ker f ≤ RingHom.ker z) {q : X} (n : f q ≠ 0) (h : z q = 0) (B B' : Matrix ι ι X) :
    (Matrix.fromBlocks (B.map z) (B'.map z) 0 (B.map z)).rank ≤ (B.map f).rank + ((B + q • B').map f).rank := by
  have mono (M : Matrix (ι ⊕ ι) (ι ⊕ ι) X) : (M.map z).rank ≤ (M.map f).rank := by
    obtain ⟨a, b, ne⟩ := (ArtinSoluble.G.le_rank_iff (M.map z) _).1 le_rfl
    exact (ArtinSoluble.G.le_rank_iff (M.map f) _).2 ⟨a, b, fun h => ne ((z.map_det (M.submatrix a b)).symm.trans (le ((f.map_det _).trans h)))⟩
  have := mono (.fromBlocks B B' 0 (B + q • B'))
  simp only [Matrix.fromBlocks_map, Matrix.map_add, Matrix.map_smul', map_add, map_mul, implies_true, Matrix.map_zero, map_zero, h, zero_smul, add_zero] at this ⊢
  refine this.trans ?_
  generalize B.map f = b, B'.map f = b', f q = c at n
  have rk (u v : Matrix ι ι k) (b u' v' : Matrix ι ι k) : (u.fromRows v * b * u'.fromCols v').rank ≤ b.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine le_trans (le_trans (le_of_eq ?_) ((Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)))
    (add_le_add (rk 1 0 b 1 (-c⁻¹ • 1)) (rk (c⁻¹ • 1) 1 _ 0 1))
  rw [← Matrix.mulVecLin_add]
  refine congrArg Matrix.rank ?_
  rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
  simp [n]

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
