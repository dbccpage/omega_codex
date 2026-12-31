import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.CrossIdentity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.TriangularPoint
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An

open PowerSeries (constantCoeff)

theorem core {D I : Type} [CommRing D] [IsDomain D] {x : D} {θ Ξ : I → PowerSeries D} (cross : ∀ r r', θ r * Ξ r' = θ r' * Ξ r)
    (rad : (PowerSeries.X : PowerSeries D) ∈ (Ideal.span (Set.range Ξ)).radical) (zero : ∀ r, PowerSeries.C x ∣ θ r) {r} (ne : constantCoeff (Ξ r) ≠ 0) (dv : x ∣ constantCoeff (Ξ r)) :
    x ^ 2 ∣ constantCoeff (θ r) := by
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.1 rad
  obtain ⟨a, ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 hk
  obtain ⟨b, e⟩ : PowerSeries.C x * Ξ r ∣ PowerSeries.X ^ k * θ r := by
    rw [← ha, Finsupp.sum, Finset.sum_mul]
    refine Finset.dvd_sum fun s _ => ?_
    rw [mul_assoc, mul_comm (Ξ s), cross]
    exact Dvd.dvd.mul_left (mul_dvd_mul_right (zero s) (Ξ r)) (a s)
  have nd : ¬ PowerSeries.X ∣ PowerSeries.C x * Ξ r := by
    rw [PowerSeries.X_dvd_iff, map_mul, PowerSeries.constantCoeff_C]; exact mul_ne_zero (ne_zero_of_dvd_ne_zero ne dv) ne
  have d : PowerSeries.X ^ k ∣ PowerSeries.C x * Ξ r * b := Dvd.intro (θ r) e
  obtain ⟨c, hc⟩ := (PowerSeries.X_prime (R := D)).pow_dvd_of_dvd_mul_left k nd d
  have e' : θ r = PowerSeries.C x * Ξ r * c := mul_left_cancel₀ (pow_ne_zero k (PowerSeries.X_ne_zero (R := D))) (by rw [e, hc]; ring)
  rw [e', map_mul, map_mul, PowerSeries.constantCoeff_C, pow_two]
  exact (mul_dvd_mul_left x dv).mul_right _

variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G (Fin N) R} {ι : 𝕆 R →+* PowerSeries C}

theorem irr_map {A A' Γ : Type} [CommRing A] [CommRing A'] {y : Γ → Matrix ν ν A} {c : A} (h : ∀ a, c • a ∈ Submodule.span A (Set.range y)) (f : A →+* A') (a) :
    f c • a ∈ Submodule.span A' (Set.range fun g => (y g).map f) := by
  have k (b) (h : b ∈ Submodule.span A (Set.range y)) : b.map f ∈ Submodule.span A' (Set.range fun g => (y g).map f) := by
    induction h using Submodule.span_induction with
    | mem a h => obtain ⟨s, rfl⟩ := h; exact Submodule.subset_span ⟨s, rfl⟩
    | zero => simp
    | add a b _ _ h k => convert add_mem h k using 1; ext; simp
    | smul a b _ h => convert Submodule.smul_mem _ (f a) h using 1; ext; simp
  induction a using Matrix.induction_on' with
  | h_zero => simp
  | h_add a b h k => rw [smul_add]; exact add_mem h k
  | h_std_basis i l a => simpa [mul_comm] using Submodule.smul_mem _ a (k _ (h (.single i l 1)))

set_option maxHeartbeats 600000 in
theorem no_zero (h : Good X S x) (mu : ∃ ζ : u.K, IsPrimitiveRoot ζ p) (arc : IsArc (baseCoefficientHom j) ι) (disc : IsDisc u w (x.map (restrictToBase ι)))
    {θ : ∀ T, Retr 𝒯 X T → 𝒯.E.𝔸 (𝕆 R)} {ω a d : 𝕆 R} {b 𝔰} (a0 : ι a ≠ 0) (d0 : ι d ≠ 0) (ct : ∀ T ≥ S, ∀ r, Continues t (baseCoefficientHom j) M w ω (a • θ T r) b)
    (sel : ∀ T, S.DeepLE T → IsSel t S j x (θ T)) (mild : Mild t S M w ω θ (ctr ι)) (mv : 𝔰 ∉ cmType u.K t)
    (zero : ∀ T, S.DeepLE T → ∀ r (A : FiniteBanachAlgebra C) (q : PowerSeries C →ₐ[C] A),
      CompZero t C M w ω (d • θ T r) b 𝔰 (q.toRingHom.comp ι) fun g => algebraMap C A (restrictToBase (ctr ι) (cpt x u g ⊤ ⊤))) : False := by
  have pt : IsPoint (ctr ι) := arc.toIsPt.1
  have o : IsOrd ((cpt x u).map (restrictToBase (ctr ι))) w := disc.ord
  obtain ⟨pt', lt⟩ := isPoint_restrictToBase₂ (p := p) pt
  obtain ⟨m, γ, hb, hi, cp, e⟩ := 𝒯.exists_comp mu o (fun g => by
    have := lt _ (h.one (B.loc F.K u.emb g) ⊤ ⊤)
    rwa [Matrix.sub_apply, Matrix.one_apply_eq, map_sub, map_one] at this) mv b
  obtain ⟨c, lim, cond, gr₀, gr⟩ := ArtinAllFieldsProofs.CochainLinearForms.exists_forms' 𝔈 γ (σ := Half u × Fin N) pt' (cont_cpt h.toSmall u) (fun g => h.one _) o disc.anti disc.two hi disc.v2 cp e
    (by rw [card_half, Fintype.card_fin])
  have reg := γ.regular pt' o hi
  rw [← γ.atU_taylor pt pt'] at cond gr₀ gr reg
  have half : IsHalf x (γ.tay pt) c := ⟨reg, cond, γ.moves pt (cp.exists_ne_of_isComp_of_high hi)⟩
  have tri (g i k) (l : k < i) : γ.tay pt (algebraMap R _ (x g i k)) = 0 :=
    (γ.tay_const pt _).trans ((congrArg PowerSeries.C (disc.tri g i k l)).trans (map_zero _))
  obtain ⟨f, c', half', f0, fc, c0, cross⟩ := ArtinAllFieldsProofs.PowerSeriesAlongArc.join M h arc pt disc hi γ half lim
  let q := algebraMap (PowerSeries C) (FractionRing (PowerSeries C))
  have ne := often_xi_of_tri t j h (half.map q) (fun g i k l => by rw [RingHom.comp_apply, tri g i k l, map_zero]) (gr _ q (IsFractionRing.injective _ _))
    fun i e l => (γ.diag_ne pt' o hi i e l).imp fun g h => by
      rw [← γ.atU_taylor pt pt'] at h
      simp only [RingHom.comp_apply] at h ⊢
      exact (map_ne_zero_iff q (IsFractionRing.injective _ _)).2 h
  obtain ⟨n, irr⟩ := disc.irr
  have rad := eventually_mem_radical_span_xi t j h half' (y := .X ^ n) fun a => by
    have e : f.comp (algebraMap R _) = (PowerSeries.map PowerSeries.C).comp (restrictToBase ι) := RingHom.ext fun a => by
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R (𝕆 R), fc]; rfl
    have := irr_map irr (PowerSeries.map PowerSeries.C) a
    rw [map_pow, PowerSeries.map_X] at this
    rwa [e]
  obtain ⟨T, dp, _, rad, ne, ord⟩ := (eventually_deepLE_mods.and ((eventually_mods_nonempty_uRetr₂ (𝒯 := 𝒯) h.fld h.fixed h.le le_rfl).and (rad.and (ne.and (mild m hi (cp.exists_ne_of_isComp_of_high hi) γ))))).exists
  obtain ⟨r, ne, ord⟩ := (dense_of_mem_residual (ne.and ord)).nonempty
  choose φ hφ using fun r : TameUnramifiedRetraction 𝒯 X S T => (ct T dp.le r.1).arc hb arc a0 disc.anti hi
  obtain ⟨ε, cross⟩ := cross T dp.le ω _ φ (sel T dp) hφ
  have xi0 : constantCoeff (r.1.xi t j x f c') = r.1.xi t j x (γ.tay pt) c := by rw [r.1.map_xi, ← f0, funext c0]
  have two := core (x := (.X : PowerSeries C)) cross (Ideal.mem_radical_of_pow_mem rad) (fun r => by
      have dv (k : ℕ) : PowerSeries.X ∣ γ.jet (φ r k) := by
        rw [PowerSeries.X_dvd_iff, γ.jet_zero ((hφ r).1 k)]
        refine (hφ r).zero arc d0 γ.mem_hyp (fun A q => zero T dp r.1 A q m γ hb cp fun s => ?_) k
        rw [Algebra.smul_def, ← map_mul, IsScalarTower.algebraMap_apply ℂ_[p] C A]
        exact congrArg _ ((e s).trans (IsScalarTower.algebraMap_apply _ ℂ_[p] C _))
      choose y hy using dv
      exact Dvd.dvd.mul_left ⟨.mk y, PowerSeries.ext fun k => by simp [hy]⟩ _) (r := r)
    (fun z => ne (by rw [← r.1.map_xi, ← xi0, z, map_zero])) (by
      rw [xi0, PowerSeries.X_dvd_iff, r.1.map_xi]
      exact Retr.xi_eq_zero t j h (half.map (constantCoeff (R := C))) (fun g i k l => by rw [RingHom.comp_apply, tri g i k l, map_zero]) gr₀
        (fun i e l => (γ.diag_constantCoeff_ne_zero pt' o hi i e l).imp fun g h => by
          rw [← γ.atU_taylor pt pt'] at h
          simpa only [RingHom.comp_apply] using h) dp.le r.1)
  rw [map_mul, ((ε r).isUnit.map _).dvd_mul_left, PowerSeries.constantCoeff_mk] at two
  exact ((hφ r).centre.hasOrderLEAlong_iff arc.toIsPt).1 ord ((pow_dvd_pow _ (Nat.succ_le_succ (collisionCount_le_one disc.anti.injective))).trans two)

end ArtinAllFields.EF.Companions₂
