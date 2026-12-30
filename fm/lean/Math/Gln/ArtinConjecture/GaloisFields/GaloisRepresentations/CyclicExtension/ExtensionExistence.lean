import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Representation
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Identities
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r14_1

theorem exists_ext {G A M : Type} [Group G] [Monoid A] [Monoid M] {f : ℕ} [NeZero f]
    (π : G →* Multiplicative (ZMod f)) (τ : G) (hτ : π τ = Multiplicative.ofAdd 1) (v : G →* A) (hv : v τ = 1)
    (r : π.ker →* M) (hr : ∀ x : π.ker, v x = 1 → r x = 1) :
    (∀ g, ∃ (x : π.ker) (a : ℕ), g = x * τ ^ a) ∧
    ∃ V : G →* M, (∀ x : π.ker, V x = r x) ∧ V τ = 1 ∧ ∀ g, v g = 1 → V g = 1 := by
  have hdec : ∀ g, ∃ (x : π.ker) (a : ℕ), g = x * τ ^ a := by
    intro g
    refine ⟨⟨g * (τ ^ (Multiplicative.toAdd (π g)).val)⁻¹, ?_⟩, (Multiplicative.toAdd (π g)).val, by simp⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hτ]
    apply Multiplicative.toAdd.injective
    simp
  refine ⟨hdec, ?_⟩
  choose x a hx using hdec
  have hvx : ∀ g, v (x g) = v g := fun g => by
    conv_rhs => rw [hx g]
    rw [map_mul, map_pow, hv, one_pow, mul_one]
  have hwd : ∀ y z : π.ker, v y = v z → r y = r z := fun y z h => by
    have hr' : r (y * z⁻¹) = 1 := hr _ (by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, h, ← map_mul, mul_inv_cancel, map_one])
    calc r y = r (y * z⁻¹ * z) := by rw [inv_mul_cancel_right]
      _ = r z := by rw [map_mul, hr', one_mul]
  refine ⟨{ toFun := fun g => r (x g)
            map_one' := (hwd _ 1 (by rw [hvx, Subgroup.coe_one])).trans (map_one r)
            map_mul' := fun g h => by
              refine (hwd _ (x g * x h) ?_).trans (map_mul r _ _)
              rw [hvx, Subgroup.coe_mul, map_mul, map_mul, hvx, hvx] }, fun y => hwd _ _ (hvx _), ?_, fun g hg => ?_⟩
  · exact (hwd _ 1 (by rw [hvx, hv, Subgroup.coe_one, map_one])).trans (map_one r)
  · exact hr _ ((hvx g).trans hg)

theorem map_residue_eq_one {R ι : Type} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    A.map (residue R) = 1 ↔ ∀ x y, (A - 1) x y ∈ nonunits R := by
  constructor
  · intro h x y
    have := congrFun (congrFun h x) y
    rw [← mem_maximalIdeal, ← residue_eq_zero_iff]
    simp only [Matrix.sub_apply, map_sub]
    rw [Matrix.map_apply] at this
    rw [this, Matrix.one_apply, Matrix.one_apply, apply_ite (residue R), map_one, map_zero, sub_self]
  · intro h
    ext x y
    have := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 (h x y))
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this, Matrix.one_apply, Matrix.one_apply, apply_ite (residue R), map_one, map_zero]

theorem spans_map {G n R S : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (r : G →* Matrix n n R) (f : R →+* S) (h : ArtinGalois.ReciprocityTheoremAssembly.Spans r) :
    Submodule.span S (Set.range fun g => (r g).map f) = ⊤ := by
  set P := Submodule.span S (Set.range fun g => (r g).map f)
  have hm : ∀ A : Matrix n n R, A.map f ∈ P := fun A => by
    have hA : A ∈ Submodule.span R (Set.range r) := by rw [show Submodule.span R (Set.range r) = ⊤ from h]; trivial
    induction hA using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨g, rfl⟩ := hA
      exact Submodule.subset_span ⟨g, rfl⟩
    | zero => rw [Matrix.map_zero f (map_zero f)]; exact zero_mem P
    | add A B _ _ hA hB => rw [Matrix.map_add f (map_add f)]; exact add_mem hA hB
    | smul c A _ hA => rw [show (c • A).map f = f c • A.map f by ext; simp]; exact P.smul_mem _ hA
  rw [eq_top_iff]
  intro A _
  rw [Matrix.matrix_eq_sum_single A]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have := P.smul_mem (A i j) (hm (Matrix.single i j 1))
  rwa [Matrix.map_single, map_one, Matrix.smul_single, smul_eq_mul, mul_one] at this

variable {p : ℕ} [Fact p.Prime]

theorem π_c (D : Setting p) {n : ℕ} (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc D.F (p ^ n)) : C.π ⟨D.c, D.c_mem_F⟩ = 1 := by
  have hN : D.N ≤ D.F.toSubgroup := D.N_le_K.trans D.K_le_F
  have hc2 : D.c * D.c ∈ D.N := D.c_sq
  have hpow : ∀ g : D.F.toSubgroup, C.π g ^ p ^ n = 1 := fun g => by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one]
  have h2 : C.π ⟨D.c, D.c_mem_F⟩ * C.π ⟨D.c, D.c_mem_F⟩ = 1 := by
    rw [← map_mul]; exact D.map_N_of_pow hN C.π C.opn hpow hc2
  obtain ⟨m, hm⟩ := D.p_odd.pow (n := n)
  have := (congrArg (C.π ⟨D.c, D.c_mem_F⟩ ^ ·) hm.symm).trans (hpow _)
  rwa [pow_succ, pow_mul, pow_two, h2, one_pow, one_mul] at this

theorem rep_conj_eq_one_of_eq_one (D : Setting p) {g : D.GK} (h : D.V₀ g = 1) : D.V₀ (D.cK g) = 1 := by
  ext i j
  rw [show D.V₀ (D.cK g) i j = D.V₀ g⁻¹ (-j) (-i) from D.V_cK_eq_V_inv_neg D.θ₀ g i j]
  have : D.V₀ g⁻¹ = 1 := by
    have e : D.V₀ g⁻¹ * D.V₀ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rwa [h, mul_one] at e
  rw [this, Matrix.one_apply, Matrix.one_apply]
  simp [eq_comm]

theorem V₀_τ (D : Setting p) {z : Place p} (hz : ArtinGalois.ReciprocityTheoremAssembly.Spl D z) {τ : D.GK} (h : z.IsTau D.K τ) :
    D.V₀ τ = 1 := by
  have hK1 : (τ : 𝔾 p) ∈ D.K1 := hz.2 ⟨z.I_le_D h.1.1, D.K_le_F τ.2⟩
  change D.V D.θ₀ τ = 1
  simp [D.V_K1 D.θ₀ hK1, D.ξ_unram _ z hz.1.2 _ h.1.1 τ.2]

end ArtinGaloisProofs.r14_1

open ArtinGaloisProofs.r14_1 in
theorem ArtinGalois.ReciprocityTheoremAssembly.r14_1w_holds : ArtinGalois.ReciprocityTheoremAssembly.PolarisedExtensionExistsUnique := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.PolarisedExtensionExistsUnique ArtinGalois.ReciprocityTheoremAssembly.ForallCyclicExtensionSettings
  intro hA h141 p _ 𝓦 hL 𝔰 hEq R _ hR f hf hfγ
  obtain ⟨hN, hloc, hcomp⟩ := hR
  set D := 𝓦.D 𝔰.i with hD
  set D' := 𝓦.D 𝔰.i' with hD'
  have he : ArtinGalois.ReciprocityTheoremAssembly.Ext D D' := hL.ext 𝔰.h
  have : NeZero (p ^ 𝔰.n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let π : D.GK →* Multiplicative (ZMod (p ^ 𝔰.n)) := 𝔰.C.π.comp (Subgroup.inclusion D.K_le_F)
  have hπ : ∀ g : D.GK, π g = 1 ↔ (g : 𝔾 p) ∈ D'.K := fun g => by
    rw [he.K]
    exact ⟨fun h => ⟨g.2, (𝔰.cuts.2 ⟨g, D.K_le_F g.2⟩).2 h⟩, fun h => (𝔰.cuts.2 ⟨g, D.K_le_F g.2⟩).1 h.2⟩
  have hle : ∀ g : D'.GK, (g : 𝔾 p) ∈ D.K := fun g => 𝔰.a'.hK g.2
  let e : π.ker →* D'.GK :=
    { toFun := fun g => ⟨((g : D.GK) : 𝔾 p), (hπ g).1 g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let e' : D'.GK → π.ker := fun g => ⟨⟨g, hle g⟩, (hπ _).2 g.2⟩
  let rr : π.ker →* Matrix (ZMod p) (ZMod p) R := (MatRep.map 𝔰.r' f).comp e
  have hspan : ArtinGalois.ReciprocityTheoremAssembly.Spans rr := by
    unfold ArtinGalois.ReciprocityTheoremAssembly.Spans
    rw [← spans_map 𝔰.r' f 𝔰.hr'.spans]
    congr 1
    ext A
    exact ⟨fun ⟨g, hg⟩ => ⟨e g, hg⟩, fun ⟨g, hg⟩ => ⟨e' g, hg⟩⟩
  have hτK : 𝔰.τ.1 ∈ D.K := 𝔰.τ.2
  have hπτ : π 𝔰.τ = Multiplicative.ofAdd 1 := 𝔰.gen
  have htr : ∀ g, (𝔰.r' g).trace = ArtinGalois.ReciprocityTheoremAssembly.toHat 𝔰.a'.P ((𝓦.ρ 𝔰.i' 𝔰.k).trace g) := fun g => by
    rw [← ArtinSoluble.Det.trace_of, 𝔰.hr'.det, ArtinSoluble.Det.trace_map]
  have hrtr : ∀ g : π.ker, (rr g).trace = f (ArtinGalois.ReciprocityTheoremAssembly.toHat 𝔰.a'.P ((𝓦.ρ 𝔰.i' 𝔰.k).trace (e g))) := fun g => by
    rw [← htr, AddMonoidHom.map_trace f]
    rfl
  have heq : ∀ g g' : π.ker, (g' : D.GK) = 𝔰.τ * g * 𝔰.τ⁻¹ → (rr g').trace = (rr g).trace := fun g g' h => by
    have hp := hEq (e g) (e g') (congrArg Subtype.val h)
    have ht : 𝔰.γ ((𝓦.ρ 𝔰.i' 𝔰.k).trace (e g)) = (𝓦.ρ 𝔰.i' 𝔰.k).trace (e g') := by
      rw [ArtinSoluble.Det.trace, ArtinSoluble.Det.trace, map_neg, ← hp, Polynomial.coeff_map]
      rfl
    rw [hrtr, hrtr, ← ht]
    calc f (ArtinGalois.ReciprocityTheoremAssembly.toHat _ (𝔰.γ _)) = f (𝔰.γh (ArtinGalois.ReciprocityTheoremAssembly.toHat _ _)) := congrArg f (𝔰.hγ.2 _).symm
      _ = _ := RingHom.congr_fun hfγ _
  let cc : D.GK →* D.GK := D.cK.toMonoidHom
  have hcc : ∀ g, π (cc g) = π g := fun g => by
    change 𝔰.C.π ⟨D.c * g * D.c⁻¹, _⟩ = 𝔰.C.π ⟨g, _⟩
    rw [show (⟨D.c * g * D.c⁻¹, D.K_le_F (D.cK g).2⟩ : D.F.toSubgroup) =
      ⟨D.c, D.c_mem_F⟩ * ⟨g, D.K_le_F g.2⟩ * ⟨D.c, D.c_mem_F⟩⁻¹ from rfl, map_mul, map_mul, map_inv,
      mul_inv_cancel_comm]
  have hk : D.c⁻¹ * D'.c ∈ D'.K := by
    rw [he.K]
    refine ⟨he.c, D'.F.toSubgroup.mul_mem (D'.F.toSubgroup.inv_mem ?_) D'.c_mem_F⟩
    exact (𝔰.cuts.2 ⟨D.c, D.c_mem_F⟩).2 (π_c D 𝔰.C)
  have polarization_condition : ∀ g g' : π.ker, (g' : D.GK) = cc g → (rr g').trace = (rr g⁻¹).trace := fun g g' h => by
    let k : D'.GK := ⟨D.c⁻¹ * D'.c, hk⟩
    have hg : ((e g' : D'.GK) : 𝔾 p) = D'.c * (k⁻¹ * e g * k : D'.GK) * D'.c⁻¹ := by
      change ((g' : D.GK) : 𝔾 p) = _
      rw [h]
      change D.c * ((g : D.GK) : 𝔾 p) * D.c⁻¹ = D'.c * ((D.c⁻¹ * D'.c)⁻¹ * ((g : D.GK) : 𝔾 p) * (D.c⁻¹ * D'.c)) * D'.c⁻¹
      group
    have hpoly := (hL.r01 𝔰.i' 𝔰.k).rho.pol _ _ hg
    rw [hrtr, hrtr, map_inv e, ArtinSoluble.Det.trace, ArtinSoluble.Det.trace, hpoly,
      show (k⁻¹ * e g * k)⁻¹ = k⁻¹ * (e g)⁻¹ * k⁻¹⁻¹ by group, ArtinSoluble.Det.poly_conj]
  have hred : ∀ x : π.ker, D.V₀ x = 1 → (RingHom.mapMatrix (residue R)) (rr x) = 1 := fun x hx => by
    change (rr x).map (residue R) = 1
    rw [map_residue_eq_one]
    intro i j
    have h := 𝔰.hr'.red (e x) hx i j
    have e2 : (rr x - 1) i j = f ((𝔰.r' (e x) - 1) i j) := by
      simp [rr, Matrix.one_apply, apply_ite f]
    rw [e2]
    exact fun hu => h (hf.map_nonunit _ hu)
  obtain ⟨hdec, V, hVr, hVτ, hV1⟩ := exists_ext π 𝔰.τ hπτ D.V₀ (V₀_τ D 𝔰.spl 𝔰.tau)
    ((RingHom.mapMatrix (residue R)).toMonoidHom.comp rr) hred
  have hVpol : ArtinGalois.ReciprocityTheoremAssembly.Pol cc V := fun g => by
    obtain ⟨x, a, rfl⟩ := hdec g
    have hcx : cc x ∈ π.ker := (hcc x).trans x.2
    have hVc : V (cc 𝔰.τ) = 1 := hV1 _ (rep_conj_eq_one_of_eq_one D (V₀_τ D 𝔰.spl 𝔰.tau))
    have hVi : V (𝔰.τ ^ a)⁻¹ = 1 := by
      have e1 : V (𝔰.τ ^ a)⁻¹ * V (𝔰.τ ^ a) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      rwa [map_pow, hVτ, one_pow, mul_one] at e1
    rw [map_mul cc, map_pow cc, map_mul V, map_pow V, hVc, one_pow, mul_one, _root_.mul_inv_rev, map_mul V, hVi, one_mul,
      show (cc x) = ((⟨cc x, hcx⟩ : π.ker) : D.GK) from rfl, ← Subgroup.coe_inv, hVr, hVr]
    change ((rr _).map (residue R)).trace = ((rr _).map (residue R)).trace
    rw [← AddMonoidHom.map_trace (residue R), ← AddMonoidHom.map_trace (residue R), polarization_condition x ⟨cc x, hcx⟩ rfl]
  have h2 : IsUnit (2 : R) := by
    have h0 : IsUnit (2 : (𝓦.cf 𝔰.k).O) := by
      simpa only [map_ofNat] using (TorusCoord.isUnit_two D.p_ne_two).map (algebraMap ℤ_[p] (𝓦.cf 𝔰.k).O)
    simpa only [map_ofNat] using h0.map ((f.comp (ArtinGalois.ReciprocityTheoremAssembly.toHat 𝔰.a'.P)).comp (𝓦.Y 𝔰.i' 𝔰.k).coefficientToHeckeAlgebra)
  obtain ⟨r, ⟨hr1, hr2, hr3⟩, hu⟩ := h141 hA.2.2.2.2.2.2.1 D.GK (ZMod p) R h2 (p ^ 𝔰.n) π 𝔰.τ hπτ cc hcc rr V
    hspan heq polarization_condition (fun g => (hVr g).symm) hVτ hVpol
  refine ⟨r, ⟨fun g g' h => ?_, fun g g' h => ?_, fun g hg => ?_⟩, fun s hs => hu s ⟨fun g => ?_, fun g => ?_, fun g => ?_⟩⟩
  · have hm : g ∈ π.ker := (hπ g).2 (h ▸ g'.2)
    refine (hr1 ⟨g, hm⟩).trans ?_
    change (𝔰.r' _).map f = _
    congr 2
    exact Subtype.ext h
  · rw [show g' = cc g from Subtype.ext h]
    exact hr2 g
  · exact (map_residue_eq_one _).1 ((hr3 g).trans (hV1 _ hg))
  · exact hs.res _ (e g) rfl
  · exact hs.pol g (cc g) rfl
  · have hsτ : (s 𝔰.τ).map (residue R) = 1 := (map_residue_eq_one _).2 (hs.red _ (V₀_τ D 𝔰.spl 𝔰.tau))
    obtain ⟨x, a, rfl⟩ := hdec g
    rw [map_mul V, map_pow V, hVτ, one_pow, mul_one, hVr]
    change ((RingHom.mapMatrix (residue R)).toMonoidHom.comp s) (x * 𝔰.τ ^ a) = (rr x).map (residue R)
    rw [map_mul, map_pow]
    change (s x).map (residue R) * ((s 𝔰.τ).map (residue R)) ^ a = _
    rw [hsτ, one_pow, mul_one, hs.res _ (e x) rfl]
    rfl
