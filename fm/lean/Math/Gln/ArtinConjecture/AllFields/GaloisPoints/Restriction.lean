import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.LocalEigenvalues.ResidueDegree
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.LocalEigenvalues.PadicPowers
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.LocalEigenvalues.GeneratorDensity
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.LocalEigenvalues.EigenvalueHomomorphism
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.LocalEigenvalues.TriangularConjugation
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.FrobeniusConjugation
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.Flag
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.EigenvalueConjugation
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.Inertia
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.EigenvalueInertia
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.ModuloPolynomial
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.Evaluation
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.Basic
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {F' : Fld E} {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']
open Polynomial

def IsFlagAt (P : GPt F n R) (w : Place p) (k : Mat n R) : Prop :=
  IsUni (!up (F.prime w)) k ∧ ∀ g : F.G, (g : 𝔾 p) • (F.prime w).place = w →
    ∃ β ∈ tri n R (up (F.prime w)), triangularAlgebraMul P.t (P.x g).y (P.k (F.prime w)) = triangularAlgebraMul P.t k β

def chartPolynomial (η : Fin (n + 1) → R) (y : R[X]) : R[X] := 1 + ∑ i, C (η i) * (y - 1) ^ i.1

structure IsEigen (b : Frame F) (v : F.Prime) (c : R[X]) (η : Fin (n + 1) → R) (u : F.G → R[X]) : Prop where
  mul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, c ∣ u (g * h) - u g * u h
  cont : IsCont R fun g : Dec v => u g %ₘ c
  frob : c ∣ u (frob v) - X
  tau : c ∣ u (tau v) - chartPolynomial η (X ^ b.deg v)

def IsChartAt (b : Frame F) (c : R[X]) (η : Fin (n + 1) → R) (w : Place p) (φ τ : F.G) (η' : Fin (n + 1) → R) : Prop :=
  (∀ i, η' i ∈ Ideal.span (Set.range η)) ∧ ∃ u, IsEigen b (F.prime w) c η u ∧
    ∀ g : F.G, (g : 𝔾 p) • (F.prime w).place = w → c ∣ u (g⁻¹ * τ * g) - chartPolynomial η' (u (g⁻¹ * φ * g))

structure IsRes (le : F' ≤ F) (b : Frame F) (P : GPt F n R) (P' : GPt F' n R) : Prop where
  t : P'.t = P.t
  x : ∀ g, P'.x g = P.x (Fld.res le g)
  k : ∀ v, Wild v → IsFlagAt P v.place (P'.k v)
  η : ∀ w, Deep w → IsChartAt b (P.mat (frob (F.prime w.place))).charpoly (P.η (F.prime w.place)) w.place
    (Fld.res le (frob w)) (Fld.res le (tau w)) (P'.η w)

def Restricts (F' : Fld E) (b : Frame F) (P : GPt F n R) : Prop :=
  ∀ w : Place p, w.IsDeep F.G → P.η (F.prime w) = 0 ∨ w.resDeg F'.G = b.deg (F.prime w) * w.resDeg F.G

variable {b : Frame F} {S : F.Lev} {S' : F'.Lev} {P : GPt F n R} {P' P'' : GPt F' n R} {A : Set (Place p)} {le : F' ≤ F}

theorem restricts_of_step (h : F.IsStep F' b.ψ) (P : GPt F n R) : Restricts F' b P :=
  fun w hw => .inr (ArtinAllFieldsProofs.YRes1.resDeg_step h w hw)

variable [IsCNL R] [IsCNL R'] {v : F.Prime} {w : Place p} {c : R[X]} {η η' : Fin (n + 1) → R} {φ τ : F.G}

section
variable (hp : (p : R) ∈ maximalIdeal R) (hc : c.Monic) (hc1 : c.map (residue R) = (X - 1) ^ (n + 1))
  (hη : ∀ i, η i ∈ maximalIdeal R)
include hp hc hc1 hη
theorem exists_isEigen (b : Frame F) (hv : Deep v) : ∃ u, IsEigen b v c η u := by
  classical
  obtain ⟨U, hU, hf, ht⟩ := ArtinAllFieldsProofs.YRes1.exists_eigenHom hp hc hc1 hη (b.deg v) hv
  let u : F.G → R[X] := fun g => if h : g ∈ Dec v then AdjoinRoot.modByMonicHom hc (U ⟨g, h⟩) else 0
  have hu : ∀ g : Dec v, AdjoinRoot.mk c (u g) = U g := fun g => by
    simp only [u, dif_pos g.2]
    exact AdjoinRoot.mk_leftInverse hc (U g)
  refine ⟨u, ⟨fun g hg h hh => ?_, ?_, ?_, ?_⟩⟩
  · rw [← AdjoinRoot.mk_eq_mk, map_mul, hu ⟨g, hg⟩, hu ⟨h, hh⟩, hu ⟨g * h, mul_mem hg hh⟩, ← map_mul]
    rfl
  · refine (hU.map (AdjoinRoot.modByMonicHom hc)).congr fun g => ?_
    rw [← hu g, AdjoinRoot.modByMonicHom_mk]
  · rw [← AdjoinRoot.mk_eq_mk, hu ⟨_, frob_mem v⟩, hf, AdjoinRoot.mk_X]
  · rw [← AdjoinRoot.mk_eq_mk, hu ⟨_, tau_mem hv.not_wild⟩, ht]
    rfl
theorem existsUnique_chartAt (b : Frame F) (hw : w.IsDeep F.G) (hφ : w.IsFrob F.G φ) (hτ : ↑τ ∈ w.I) :
    ∃! η', IsChartAt b c η w φ τ η' := by
  obtain ⟨v, hv⟩ : ∃ v, v = F.prime w := ⟨_, rfl⟩
  have hm := F.mover_mem w
  have e := F.mover_smul w
  rw [← hv] at e
  have hd : Deep v := by
    show v.place.IsDeep F.G
    rw [← e]; exact hw.smul hm
  let g₀ : F.G := ⟨(F.mover w)⁻¹, inv_mem hm⟩
  have hg₀ : (g₀ : 𝔾 p) • v.place = w := by
    show (F.mover w)⁻¹ • v.place = w
    rw [← e, inv_smul_smul]
  have hx : v.place.IsFrob F.G ((g₀⁻¹ * φ * g₀ : F.G) : 𝔾 p) := by
    rw [← e]
    simpa [g₀] using hφ.smul hm
  have hy : ((g₀⁻¹ * τ * g₀ : F.G) : 𝔾 p) ∈ v.place.I := by
    rw [← hg₀, Place.mem_I_smul] at hτ
    simpa using hτ
  have hxD : g₀⁻¹ * φ * g₀ ∈ Dec v := hx.mem_D
  have hyD : g₀⁻¹ * τ * g₀ ∈ Dec v := Place.I_le_D _ hy
  obtain ⟨u, hu⟩ := exists_isEigen hp hc hc1 hη b hd
  have hr := ArtinAllFieldsProofs.YRes1.isUnit_root hc hc1
  obtain ⟨U, hUc, hU⟩ := ArtinAllFieldsProofs.YRes1.exists_hom hc hr u hu.mul hu.cont hu.frob
  have hf : U ⟨frob v, frob_mem v⟩ = AdjoinRoot.root c := by
    rw [hU, ← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_mk]; exact hu.frob
  have ht : U ⟨tau v, tau_mem hd.not_wild⟩ = AdjoinRoot.mk c (chartPolynomial η (X ^ b.deg v)) := by
    rw [hU, AdjoinRoot.mk_eq_mk]; exact hu.tau
  obtain ⟨η', ⟨h1, h2⟩, h3⟩ := ArtinAllFieldsProofs.YRes1.existsUnique_chart hc hc1 hη (b.deg v) hd U hUc hf ht
    (x := ⟨_, hxD⟩) (y := ⟨_, hyD⟩) hx hy
  have ev : ∀ (a : Fin (n + 1) → R) (q : R[X]), AdjoinRoot.mk c (chartPolynomial a q) = 1 + ∑ i, a i • (AdjoinRoot.mk c q - 1) ^ i.1 :=
    fun a q => by simp [chartPolynomial, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  refine ⟨η', ⟨h1, u, hv ▸ hu, fun g hg => ?_⟩, ?_⟩
  · rw [← hv] at hg
    have hd' : g₀⁻¹ * g ∈ Dec v := by
      show (g₀ : 𝔾 p)⁻¹ * g ∈ v.place.D
      rw [Place.mem_D, mul_smul, hg, ← hg₀, inv_smul_smul]
    obtain ⟨s, hs⟩ : ∃ s : Dec v, s = ⟨_, hd'⟩ := ⟨_, rfl⟩
    have conj : ∀ z : Dec v, U (s⁻¹ * z * s) = U z := fun z => by
      rw [map_mul, map_mul, mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul]
    have key : ∀ z : F.G, ∀ hz : g₀⁻¹ * z * g₀ ∈ Dec v, AdjoinRoot.mk c (u (g⁻¹ * z * g)) = U ⟨_, hz⟩ := fun z hz => by
      rw [← conj ⟨_, hz⟩, hU]
      refine congrArg (AdjoinRoot.mk c ∘ u) ?_
      simp [hs, mul_assoc]
    rw [← AdjoinRoot.mk_eq_mk, ev, key τ hyD, key φ hxD]
    exact h2
  · rintro a ⟨ha, u', hu', hg⟩
    rw [← hv] at hu' hg
    obtain ⟨U', hUc', hU'⟩ := ArtinAllFieldsProofs.YRes1.exists_hom hc hr u' hu'.mul hu'.cont hu'.frob
    have : Module.Finite R (AdjoinRoot c) := hc.finite_adjoinRoot
    obtain rfl : U' = U := ArtinAllFieldsProofs.YRes1.ext_dec hd U' U hUc' hUc
      (by rw [hf, hU', ← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_mk]; exact hu'.frob)
      (by rw [ht, hU', AdjoinRoot.mk_eq_mk]; exact hu'.tau)
    refine h3 a ⟨ha, ?_⟩
    have := hg g₀ hg₀
    rw [← AdjoinRoot.mk_eq_mk, ev] at this
    rw [hU', hU']
    exact this
end
theorem IsChartAt.map (hc : c.Monic) (h : IsChartAt b c η w φ τ η') (f : R →+* R') [IsLocalHom f] :
    IsChartAt b (c.map f) (f ∘ η) w φ τ (f ∘ η') := by
  obtain ⟨hs, u, hu, hg⟩ := h
  have hd : ∀ {a : R[X]}, c ∣ a → c.map f ∣ a.map f := fun h => Polynomial.map_dvd f h
  have hcp : ∀ (a : Fin (n + 1) → R) (q : R[X]), (chartPolynomial a q).map f = chartPolynomial (f ∘ a) (q.map f) := fun a q => by
    simp [chartPolynomial, Polynomial.map_sum]
  refine ⟨fun i => ?_, fun g => (u g).map f, ⟨fun g hg' h hh => ?_, ?_, ?_, ?_⟩, fun g hg' => ?_⟩
  · rw [Set.range_comp, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem f (hs i)
  · simpa using hd (hu.mul g hg' h hh)
  · let := f.toAlgebra
    refine ((hu.cont.map (Polynomial.mapAlgHom (Algebra.ofId R R')).toLinearMap).extend (IsCont.jacobson_le f)).congr fun g => ?_
    exact map_modByMonic f hc
  · simpa using hd hu.frob
  · simpa [hcp] using hd hu.tau
  · simpa [hcp] using hd (hg g hg')
theorem IsLocPt.aeval_eigen (h : IsLocPt b S P) (hv : Deep v) {u} (hu : IsEigen b v (P.mat (frob v)).charpoly (P.η v) u)
    {g} (hg : g ∈ Dec v) : aeval (Ot.of P.t (P.x (frob v)).y) (u g) = Ot.of P.t (P.x g).y := by
  obtain ⟨α, hα⟩ : ∃ α, α = Ot.of P.t (P.x (frob v)).y := ⟨_, rfl⟩
  rw [← hα]
  obtain ⟨c, hce⟩ : ∃ c, c = (P.mat (frob v)).charpoly := ⟨_, rfl⟩
  rw [← hce] at hu
  have hc : c.Monic := hce ▸ Matrix.charpoly_monic _
  have h0 : aeval α c = 0 := by rw [hα, hce]; exact Ot.aeval_charpoly P.t _
  let X' : F.G →* Ot P.t :=
    ⟨⟨fun g => Ot.of P.t (P.x g).y, by simp [h.one]⟩, fun g g' => by simp [h.mul]⟩
  have hm : ∀ q q' : R[X], c ∣ q - q' → aeval α q = aeval α q' := fun q q' ⟨r, hr⟩ => by
    rw [← sub_eq_zero, ← map_sub, hr, map_mul, h0, zero_mul]
  have hαu : IsUnit α := by
    exact hα ▸ (Group.isUnit (frob v)).map X'
  have hfr : aeval α (u (frob v)) = α := by rw [hm _ _ hu.frob, aeval_X]
  let U : Dec v →* Ot P.t :=
    ⟨⟨fun g => aeval α (u g), hαu.mul_left_cancel (by
      have := hm _ _ (hu.mul _ (frob_mem v) 1 (one_mem _))
      rw [mul_one, map_mul, hfr] at this
      rw [mul_one]
      exact this.symm)⟩, fun g g' => (hm _ _ (hu.mul g g.2 g' g'.2)).trans (map_mul _ _ _)⟩
  have hUc : IsCont R fun g => U g := by
    refine (hu.cont.map (aeval α).toLinearMap).congr fun g => ?_
    show aeval α (u g %ₘ c) = aeval α (u g)
    exact hm _ _ ⟨-(u g /ₘ c), by linear_combination modByMonic_add_div (u g) c⟩
  have hXc : IsCont R fun g : Dec v => X' g := by
    refine (IsCont.comp ?_ continuous_subtype_val)
    exact (IsCont.pi fun i => IsCont.pi fun k => h.cont_y i k).map (Ot.of P.t).toLinearMap
  have e : U = X'.comp (Dec v).subtype := by
    refine ArtinAllFieldsProofs.YRes1.ext_dec hv U (X'.comp (Dec v).subtype) hUc hXc ?_ ?_
    · exact hfr.trans hα
    · show aeval α (u (tau v)) = Ot.of P.t (P.x (tau v)).y
      rw [hm _ _ hu.tau, h.chart v hv, map_add, Ot.of_one, orderPolyShift, map_sum, chartPolynomial, map_add, map_one, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_mul, aeval_C, ← Algebra.smul_def, map_smul, Ot.of_opow, map_sub, map_pow, map_sub, map_one, map_pow, aeval_X,
        Ot.of_one, hα]
      have := map_pow X' (frob v) (b.deg v)
      exact congrArg (fun z => P.η v i • (z - 1) ^ i.1) this.symm
  exact DFunLike.congr_fun e ⟨g, hg⟩

theorem IsLocPt.existsUnique_flagAt (h : IsLocPt b S P) (hw : w ∈ pPlaces p) : ∃! k, IsFlagAt P w k := by
  obtain ⟨v, hv⟩ : ∃ v, v = F.prime w := ⟨_, rfl⟩
  have e := F.mover_smul w
  rw [← hv] at e
  have hW : Wild v := by
    show v.place ∈ pPlaces p
    rw [← e]; exact Place.smul_mem_pPlaces.mpr hw
  let g₀ : F.G := ⟨(F.mover w)⁻¹, inv_mem (F.mover_mem w)⟩
  have hg₀ : (g₀ : 𝔾 p) • v.place = w := by
    show (F.mover w)⁻¹ • v.place = w
    rw [← e, inv_smul_smul]
  let X' : F.G →* Ot P.t :=
    ⟨⟨fun g => Ot.of P.t (P.x g).y, by simp [h.one]⟩, fun g g' => by simp [h.mul]⟩
  have hk1 := congrArg El.y ((h.uni v).uinv P.t).2.1
  have hk2 := congrArg El.y ((h.uni v).uinv P.t).2.2
  simp only [groupMul_y_eq_algebraMul, El.one_y] at hk1 hk2
  have unit : ∀ {y : Mat n R}, IsUni (!up v) y → IsUnit (Ot.of P.t y) := fun {y} hy =>
    isUnit_iff_exists.2 ⟨Ot.of P.t (uinv P.t y), by
      simpa using congrArg (fun g : El n R => Ot.of P.t g.y) (hy.uinv P.t).2.2, by
      simpa using congrArg (fun g : El n R => Ot.of P.t g.y) (hy.uinv P.t).2.1⟩
  have hy0 : IsUnit (Ot.of P.t (triangularAlgebraMul P.t (P.x g₀).y (P.k v))) := by
    rw [Ot.of_algebraMul]
    exact ((Group.isUnit g₀).map X').mul (unit (h.uni v))
  have ht : ∀ j, P.t j ∈ Ring.jacobson R := fun j => by
    rw [ringJacobson_eq_maximalIdeal]
    simpa [GPt.coord, Frame.o] using h.mem (.t j)
  obtain ⟨k, hk, x₀, hx₀, e₀⟩ := exists_luDecomposition P.t ht (up v) hy0
  refine ⟨k, ⟨hv ▸ hk, fun g hg => ?_⟩, fun k' hk' => ?_⟩
  · rw [← hv] at hg ⊢
    have hd : g₀⁻¹ * g ∈ Dec v := by
      show (g₀ : 𝔾 p)⁻¹ * g ∈ v.place.D
      rw [Place.mem_D, mul_smul, hg, ← hg₀, inv_smul_smul]
    obtain ⟨s, hs⟩ : ∃ s, s = g₀⁻¹ * g := ⟨_, rfl⟩
    rw [← hs] at hd
    obtain rfl : g = g₀ * s := by rw [hs, mul_inv_cancel_left]
    refine ⟨triangularAlgebraMul P.t x₀ (P.loc v s).y, (triangularAlgebraMul_mem_triangular P.t hx₀ (h.tri v hW s hd)).1, ?_⟩
    rw [← orderMul_assoc, ← e₀, GPt.loc, unipotentConj, h.mul]
    simp only [groupMul_y_eq_algebraMul]
    simp only [orderMul_assoc]
    rw [← orderMul_assoc P.t (P.k v) (uinv P.t (P.k v)), hk2, one_orderMul]
  · obtain ⟨hu', hf⟩ := hk'
    rw [← hv] at hu' hf
    obtain ⟨β, hβ, e'⟩ := hf g₀ hg₀
    refine (luDecomposition_unique P.t hk hu' hx₀ hβ ?_ (e₀.symm.trans e')).symm
    rw [e₀, Ot.of_algebraMul] at hy0
    exact (((unit hk).unit⁻¹).isUnit.mul hy0 |> fun q => by rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at q)
theorem IsLocPt.unipotentConj_flagAt (h : IsLocPt b S P) (hv : Wild v) {a g : F.G} (hg : g ∈ Dec v) {k}
    (hk : IsFlagAt P ((a : 𝔾 p) • v.place) k) :
    let y := unipotentConj P.t k (P.x (a * g * a⁻¹))
    y.y ∈ Gal.tri n R (up v) ∧ (∀ i, y.y i i = P.δ v i g) ∧ y.e = (P.loc v g).e := by
  intro y
  have hp : F.prime ((a : 𝔾 p) • v.place) = v :=
    (F.prime_eq_iff.2 ⟨a, a.2, rfl⟩).trans (F.prime_place v)
  obtain ⟨hu, hf⟩ := hk
  rw [hp] at hu hf
  obtain ⟨β, hβ, eβ⟩ := hf a rfl
  let X' : F.G →* TriangularMonoid P.t :=
    ⟨⟨fun g => TriangularMonoid.of P.t (P.x g), by simp [h.one]⟩, fun g g' => by simp [h.mul]⟩
  have K1 : TriangularMonoid.of P.t ⟨uinv P.t k, 0⟩ * TriangularMonoid.of P.t ⟨k, 0⟩ = 1 := congrArg (TriangularMonoid.of P.t) (hu.uinv P.t).2.1
  have K2 : TriangularMonoid.of P.t ⟨k, 0⟩ * TriangularMonoid.of P.t ⟨uinv P.t k, 0⟩ = 1 := congrArg (TriangularMonoid.of P.t) (hu.uinv P.t).2.2
  have V1 : TriangularMonoid.of P.t ⟨uinv P.t (P.k v), 0⟩ * TriangularMonoid.of P.t ⟨P.k v, 0⟩ = 1 := congrArg (TriangularMonoid.of P.t) ((h.uni v).uinv P.t).2.1
  have V2 : TriangularMonoid.of P.t ⟨P.k v, 0⟩ * TriangularMonoid.of P.t ⟨uinv P.t (P.k v), 0⟩ = 1 := congrArg (TriangularMonoid.of P.t) ((h.uni v).uinv P.t).2.2
  obtain ⟨B, hB⟩ : ∃ B, B = groupLaw₂ P.t (groupLaw₂ P.t ⟨uinv P.t k, 0⟩ (P.x a)) ⟨P.k v, 0⟩ := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = groupLaw₂ P.t (groupLaw₂ P.t ⟨uinv P.t (P.k v), 0⟩ (P.x a⁻¹)) ⟨k, 0⟩ := ⟨_, rfl⟩
  have c2 : ∀ {u u' : TriangularMonoid P.t}, u * u' = 1 → ∀ z, u * (u' * z) = z := fun e z => by rw [← mul_assoc, e, one_mul]
  have A1 : X' a * X' a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have A2 : X' a⁻¹ * X' a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have e1 : groupLaw₂ P.t B B' = 1 := (TriangularMonoid.of P.t).injective <| by
    subst hB hB'
    rw [TriangularMonoid.of_one, TriangularMonoid.of_groupMul, TriangularMonoid.of_groupMul, TriangularMonoid.of_groupMul, TriangularMonoid.of_groupMul, TriangularMonoid.of_groupMul]
    change _ * X' a * _ * (_ * X' a⁻¹ * _) = 1
    simp only [mul_assoc]
    rw [c2 V2, c2 A1, K1]
  have e2 : groupLaw₂ P.t B' B = 1 := (TriangularMonoid.of P.t).injective <| by
    subst hB hB'
    rw [TriangularMonoid.of_one, TriangularMonoid.of_groupMul, TriangularMonoid.of_groupMul, TriangularMonoid.of_groupMul, TriangularMonoid.of_groupMul, TriangularMonoid.of_groupMul]
    change _ * X' a⁻¹ * _ * (_ * X' a * _) = 1
    simp only [mul_assoc]
    rw [c2 K2, c2 A2, V1]
  have hy : y = groupLaw₂ P.t (groupLaw₂ P.t B (P.loc v g)) B' := (TriangularMonoid.of P.t).injective <| by
    subst hB hB'
    show TriangularMonoid.of P.t (unipotentConj P.t k (P.x (a * g * a⁻¹))) = TriangularMonoid.of P.t (groupLaw₂ P.t (groupLaw₂ P.t _ (unipotentConj P.t (P.k v) (P.x g))) _)
    simp only [unipotentConj, TriangularMonoid.of_groupMul]
    change _ * X' (a * g * a⁻¹) * _ = _ * X' a * _ * (_ * X' g * _) * (_ * X' a⁻¹ * _)
    simp only [map_mul, mul_assoc, c2 V2]
  have b1 : B.y = β := by
    rw [hB, groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, orderMul_assoc, eβ, ← orderMul_assoc]
    have := congrArg El.y (hu.uinv P.t).2.1
    simp only [groupMul_y_eq_algebraMul, El.one_y] at this
    rw [this, one_orderMul]
  have y1 : triangularAlgebraMul P.t B.y B'.y = 1 := by rw [← groupMul_y_eq_algebraMul, e1, El.one_y]
  have y2 : triangularAlgebraMul P.t B'.y B.y = 1 := by rw [← groupMul_y_eq_algebraMul, e2, El.one_y]
  have hBu : IsUnit (Ot.of P.t B.y) :=
    isUnit_iff_exists.2 ⟨Ot.of P.t B'.y, by rw [← Ot.of_algebraMul, y1, Ot.of_one], by rw [← Ot.of_algebraMul, y2, Ot.of_one]⟩
  have hBt : B.y ∈ Gal.tri n R (up v) := b1 ▸ hβ
  rw [hy]
  exact ArtinAllFieldsProofs.YRes1.conj_tri (h.tri v hv g hg) hBt (ArtinAllFieldsProofs.YRes1.inv_mem_tri hBt y1 hBu) e1

theorem IsLocPt.exists_res (h : IsLocPt b S P) (le : F' ≤ F) (hA : IsStable F.G b.A) (hS : S.set ⊆ S'.set)
    (hr : Restricts F' b P) : ∃ P', IsRes le b P P' ∧ IsLocPt (.std F' b.A) S' P' := by
  classical
  have GlobalHeckeOperator (u : F'.Prime) : ∃ k : Mat n R, (Wild u → IsFlagAt P u.place k) ∧ (¬ Wild u → k = 1) := by
    by_cases hu : Wild u
    · obtain ⟨k, hk, -⟩ := h.existsUnique_flagAt (w := u.place) hu
      exact ⟨k, fun _ => hk, fun a => absurd hu a⟩
    · exact ⟨1, fun a => absurd a hu, fun _ => rfl⟩
  have hηex (u : F'.Prime) : ∃ η' : Fin (n + 1) → R, (Deep u → IsChartAt b (P.mat (frob (F.prime u.place))).charpoly
      (P.η (F.prime u.place)) u.place (Fld.res le (frob u)) (Fld.res le (tau u)) η') ∧ (¬ Deep u → η' = 0) := by
    by_cases hu : Deep u
    swap
    · exact ⟨0, fun a => absurd a hu, fun _ => rfl⟩
    have hd : u.place.IsDeep F.G := ArtinAllFieldsProofs.YRes2.deep_of_le le hu
    obtain ⟨v, hv⟩ : ∃ v, v = F.prime u.place := ⟨_, rfl⟩
    rw [← hv]
    let m : F.G := ⟨F.mover u.place, F.mover_mem u.place⟩
    have hmv : (m : 𝔾 p) • u.place = v.place := hv ▸ F.mover_smul u.place
    have dv : Deep v := (hmv ▸ hd.smul m.2 : v.place.IsDeep F.G)
    obtain ⟨c, hc⟩ : ∃ c, c = (P.mat (frob v)).charpoly := ⟨_, rfl⟩
    rw [← hc]
    have cm : c.Monic := hc ▸ Matrix.charpoly_monic _
    have cr : c.map (residue R) = (X - 1) ^ (n + 1) := hc ▸ ArtinAllFieldsProofs.YRes2.charpoly_res h _
    have c0 : IsUnit (c.coeff 0) := by
      refine (isUnit_map_iff (residue R) _).1 ?_
      rw [← coeff_map, cr, coeff_zero_eq_eval_zero]
      simpa using IsUnit.pow (n + 1) (isUnit_one.neg : IsUnit (-1 : ResidueField R))
    obtain ⟨U, hU⟩ := exists_isEigen h.p_mem cm cr (ArtinAllFieldsProofs.YRes2.η_mem h v) b dv
    obtain ⟨d, hd'⟩ : ∃ d, d = b.deg v := ⟨_, rfl⟩
    obtain ⟨cd, hcd⟩ : ∃ cd, cd = (P.mat (frob v) ^ d).charpoly := ⟨_, rfl⟩
    have cdm : cd.Monic := hcd ▸ Matrix.charpoly_monic _
    have cdn : cd.natDegree = n + 1 := by rw [hcd, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hdvd : c ∣ cd.comp (X ^ d) := hc ▸ hcd ▸ ArtinAllFieldsProofs.YRes2.charpoly_dvd_comp _ _
    have key {a : R[X]} (e : cd ∣ a) : c ∣ a.comp (X ^ d) := by
      obtain ⟨q, rfl⟩ := e; rw [mul_comp]; exact hdvd.mul_right _
    have u1 := ArtinAllFieldsProofs.YRes2.eig_one hU.mul (frob_mem v) hU.frob c0
    have hI : P.ηIdeal v ≤ maximalIdeal R := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ArtinAllFieldsProofs.YRes2.η_mem h v j)
    have inert {g : F.G} (hg : (g : 𝔾 p) ∈ v.place.I) :
        ∃ s, s - 1 ∈ ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal cd (P.ηIdeal v) ∧ c ∣ U g - s.comp (X ^ d) := by
      refine ArtinAllFieldsProofs.YRes2.eig_inertia_comp (s₀ := chartPolynomial (P.η v) X) hU.mul hU.cont u1 dv.1 (isTau_tau (Deep.not_wild dv)).1
        (tau_mem (Deep.not_wild dv)) cdm cdn hdvd hI ?_ ?_ hg
      · rw [chartPolynomial, add_sub_cancel_left]
        exact sum_mem fun j _ => ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.C_mul (Ideal.subset_span (Set.mem_range_self j)) _
      · have e : (chartPolynomial (P.η v) X).comp (X ^ d) = chartPolynomial (P.η v) (X ^ b.deg v) := by simp [chartPolynomial, hd', sum_comp]
        rw [e]; exact hU.tau
    have decI {g : F.G} (hg : (g : 𝔾 p) ∈ v.place.I) : g ∈ Dec v := v.place.I_le_D hg
    have hτI : ((m * Fld.res le (tau u) * m⁻¹ : F.G) : 𝔾 p) ∈ v.place.I := by
      rw [← hmv]; exact Place.conj_mem_I_smul.2 (Subgroup.mem_inf.1 (isTau_tau (Deep.not_wild hu)).1.1).1
    have hφD : m * Fld.res le (frob u) * m⁻¹ ∈ Dec v := by
      show ((m * Fld.res le (frob u) * m⁻¹ : F.G) : 𝔾 p) ∈ v.place.D
      rw [← hmv]; exact Place.conj_mem_D_smul.2 (frob_mem u)
    obtain ⟨s, hs, hsu⟩ := inert hτI
    suffices ∃ η' : Fin (n + 1) → R, (∀ i, η' i ∈ P.ηIdeal v) ∧
        c ∣ U (m * Fld.res le (tau u) * m⁻¹) - chartPolynomial η' (U (m * Fld.res le (frob u) * m⁻¹)) by
      obtain ⟨η', h1, h2⟩ := this
      refine ⟨η', fun _ => ⟨h1, U, hv ▸ hU, fun g hg => ?_⟩, fun a => absurd hu a⟩
      rw [← hv] at hg
      have hh : m * g ∈ Dec v := by
        show ((m * g : F.G) : 𝔾 p) ∈ v.place.D
        rw [Place.mem_D, Subgroup.coe_mul, mul_smul, hg, hmv]
      have cj {x : F.G} (hx : m * x * m⁻¹ ∈ Dec v) : c ∣ U (g⁻¹ * x * g) - U (m * x * m⁻¹) := by
        have := ArtinAllFieldsProofs.YRes2.eig_conj hU.mul u1 hh hx
        rwa [show (m * g)⁻¹ * (m * x * m⁻¹) * (m * g) = g⁻¹ * x * g by group] at this
      obtain ⟨q, hq⟩ : U (g⁻¹ * Fld.res le (frob u) * g) - U (m * Fld.res le (frob u) * m⁻¹) ∣
          chartPolynomial η' (U (g⁻¹ * Fld.res le (frob u) * g)) - chartPolynomial η' (U (m * Fld.res le (frob u) * m⁻¹)) := by
        simp only [chartPolynomial, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
        refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
        simpa using sub_dvd_pow_sub_pow (U (g⁻¹ * Fld.res le (frob u) * g) - 1) (U (m * Fld.res le (frob u) * m⁻¹) - 1) j.1
      rw [show U (g⁻¹ * Fld.res le (tau u) * g) - chartPolynomial η' (U (g⁻¹ * Fld.res le (frob u) * g)) =
        (U (g⁻¹ * Fld.res le (tau u) * g) - U (m * Fld.res le (tau u) * m⁻¹)) +
        (U (m * Fld.res le (tau u) * m⁻¹) - chartPolynomial η' (U (m * Fld.res le (frob u) * m⁻¹))) -
        (chartPolynomial η' (U (g⁻¹ * Fld.res le (frob u) * g)) - chartPolynomial η' (U (m * Fld.res le (frob u) * m⁻¹))) by ring, hq]
      exact dvd_sub (dvd_add (cj (decI hτI)) h2) ((cj hφD).mul_right _)
    rcases hr u.place hd with e0 | e0
    · rw [← hv] at e0
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      have z : P.ηIdeal v = ⊥ := by simp [GPt.ηIdeal, e0]
      rw [z, ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal, Ideal.map_bot, sup_bot_eq, Ideal.mem_span_singleton] at hs
      rw [show U (m * Fld.res le (tau u) * m⁻¹) - chartPolynomial 0 (U (m * Fld.res le (frob u) * m⁻¹)) =
        (U (m * Fld.res le (tau u) * m⁻¹) - s.comp (X ^ d)) + (s - 1).comp (X ^ d) by simp [chartPolynomial]]
      exact dvd_add hsu (key hs)
    rw [← hv, ← hd'] at e0
    have dI : ∃ σ : F.G, (σ : 𝔾 p) ∈ v.place.I ∧ m * Fld.res le (frob u) * m⁻¹ = frob v ^ d * σ := by
      refine ⟨(frob v ^ d)⁻¹ * (m * Fld.res le (frob u) * m⁻¹), ?_, by group⟩
      exact ArtinAllFieldsProofs.YRes2.frob_pow_mem le hmv e0 (isFrob_frob v) (isFrob_frob u)
    obtain ⟨σ, hσ, hφeq⟩ := dI
    obtain ⟨t, ht, htu⟩ := inert hσ
    obtain ⟨η', hη', hη''⟩ := ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.near cdm cdn (fun j : Fin (n + 1) => (X * t - 1) ^ (j : ℕ)) (fun j => by
      obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (X * t - 1) (X - 1 : R[X]) (j : ℕ)
      rw [hq, show X * t - 1 - (X - 1) = X * (t - 1) by ring]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.mono hI ht))) hs
    refine ⟨η', hη', ?_⟩
    have hz : c ∣ U (m * Fld.res le (frob u) * m⁻¹) - (X * t).comp (X ^ d) := by
      rw [hφeq, mul_comp, X_comp, show U (frob v ^ d * σ) - X ^ d * t.comp (X ^ d) = (U (frob v ^ d * σ) - U (frob v ^ d) * U σ) +
        ((U (frob v ^ d) - U (frob v) ^ d) * U σ + (U (frob v) ^ d - X ^ d) * U σ + X ^ d * (U σ - t.comp (X ^ d))) by ring]
      exact dvd_add (hU.mul _ (pow_mem (frob_mem v) d) _ (decI hσ)) (dvd_add (dvd_add
        ((ArtinAllFieldsProofs.YRes2.eig_pow hU.mul u1 (frob_mem v) d).mul_right _) ((hU.frob.trans (sub_dvd_pow_sub_pow _ _ d)).mul_right _))
        (htu.mul_left _))
    have hw : c ∣ chartPolynomial η' ((X * t).comp (X ^ d)) - chartPolynomial η' (U (m * Fld.res le (frob u) * m⁻¹)) := by
      simp only [chartPolynomial, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _)) _
      rw [sub_sub_sub_cancel_right, ← dvd_neg, neg_sub]; exact hz
    have e : (s - 1 - ∑ j : Fin (n + 1), C (η' j) * (X * t - 1) ^ (j : ℕ)).comp (X ^ d) =
        s.comp (X ^ d) - chartPolynomial η' ((X * t).comp (X ^ d)) := by simp [chartPolynomial, sum_comp]; ring
    have := key hη''
    rw [e] at this
    rw [show U (m * Fld.res le (tau u) * m⁻¹) - chartPolynomial η' (U (m * Fld.res le (frob u) * m⁻¹)) =
      (U (m * Fld.res le (tau u) * m⁻¹) - s.comp (X ^ d)) + (s.comp (X ^ d) - chartPolynomial η' ((X * t).comp (X ^ d))) +
      (chartPolynomial η' ((X * t).comp (X ^ d)) - chartPolynomial η' (U (m * Fld.res le (frob u) * m⁻¹))) by ring]
    exact dvd_add (dvd_add hsu this) hw
  choose k hkW hk1 using GlobalHeckeOperator
  choose η hηD hη0 using hηex
  have rk : IsRes le b P ⟨P.t, fun g => P.x (Fld.res le g), k, η⟩ := ⟨rfl, fun _ => rfl, hkW, hηD⟩
  have flg (u : F'.Prime) (hu : Wild u) {g : F'.G} (hg : g ∈ Dec u) :
      let m : F.G := ⟨F.mover u.place, F.mover_mem u.place⟩
      let y := unipotentConj P.t (k u) (P.x (Fld.res le g))
      y.y ∈ tri n R (up (F.prime u.place)) ∧ (∀ i, y.y i i = P.δ (F.prime u.place) i (m * Fld.res le g * m⁻¹)) ∧
        y.e = (P.loc (F.prime u.place) (m * Fld.res le g * m⁻¹)).e := by
    intro m y
    have hg0 : m * Fld.res le g * m⁻¹ ∈ Dec (F.prime u.place) := by
      show ((m * Fld.res le g * m⁻¹ : F.G) : 𝔾 p) ∈ (F.prime u.place).place.D
      rw [← F.mover_smul u.place]; exact Place.conj_mem_D_smul.2 hg
    have ea : ((m⁻¹ : F.G) : 𝔾 p) • (F.prime u.place).place = u.place := by
      rw [← F.mover_smul u.place]; exact inv_smul_smul _ _
    have := h.unipotentConj_flagAt ((ArtinAllFieldsProofs.YRes2.wild_prime _).2 hu) (a := m⁻¹) hg0 (k := k u) (by rw [ea]; exact hkW u hu)
    rwa [show m⁻¹ * (m * Fld.res le g * m⁻¹) * m⁻¹⁻¹ = Fld.res le g by group] at this
  refine ⟨_, rk, ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hk1, ?_, ?_⟩, ?_, ?_⟩, h.p_mem, ?_⟩⟩
  · show P.x (Fld.res le 1) = 1
    rw [map_one, h.one]
  · intro g g'
    show P.x (Fld.res le (g * g')) = groupLaw₂ P.t _ _
    rw [map_mul, h.mul]
  · exact fun i j => (h.cont_y i j).comp (Fld.res le).continuous
  · exact fun j => (h.cont_e j).comp (Fld.res le).continuous
  · rintro g ⟨w, hw, hg⟩
    exact h.unr _ ⟨w, fun a => hw (hS a), hg⟩
  · intro u
    by_cases hu : Wild u
    · exact ArtinAllFieldsProofs.YRes2.up_prime u ▸ (hkW u hu).1
    · show IsUni _ (k u)
      rw [hk1 u hu]
      exact ⟨fun i j o => by
        have : i ≠ j := by rintro rfl; simp only [Out] at o; split_ifs at o <;> omega
        simp [this], fun i => by simp⟩
  · intro u hu g hg
    exact ArtinAllFieldsProofs.YRes2.up_prime u ▸ (flg u hu hg).1
  · intro u hu g hg
    obtain ⟨-, a, b'⟩ := flg u hu hg.1
    obtain ⟨z1, z2⟩ := h.tors _ ((ArtinAllFieldsProofs.YRes2.wild_prime _).2 hu) _ (ArtinAllFieldsProofs.YRes2.tors_conj le u hg)
    exact ⟨fun i => (a i).trans (z1 i), b'.trans z2⟩
  · intro u hu
    obtain ⟨v, hv⟩ : ∃ v, v = F.prime u.place := ⟨_, rfl⟩
    obtain ⟨hspan, U, hU, hch⟩ := hηD u hu
    rw [← hv] at hspan hU hch
    have hd : u.place.IsDeep F.G := ArtinAllFieldsProofs.YRes2.deep_of_le le hu
    let m : F.G := ⟨F.mover u.place, F.mover_mem u.place⟩
    have hmv : (m : 𝔾 p) • u.place = v.place := hv ▸ F.mover_smul u.place
    have dv : Deep v := (hmv ▸ hd.smul m.2 : v.place.IsDeep F.G)
    have A := hch m⁻¹ (by rw [← hmv]; simp)
    rw [inv_inv] at A
    have dec {x : F'.G} (hx : (x : 𝔾 p) ∈ u.place.D) : m * Fld.res le x * m⁻¹ ∈ Dec v := by
      show ((m * Fld.res le x * m⁻¹ : F.G) : 𝔾 p) ∈ v.place.D
      rw [← hmv]; exact Place.conj_mem_D_smul.2 hx
    obtain ⟨q, hq⟩ := A
    have E := congrArg (aeval (Ot.of P.t (P.x (frob v)).y)) hq
    rw [chartPolynomial, map_sub, map_mul, GPt.mat, Ot.aeval_charpoly, zero_mul, sub_eq_zero, map_add, map_one,
      ArtinAllFieldsProofs.YRes2.aeval_sum, h.aeval_eigen dv hU (dec (tau_mem (Deep.not_wild hu))), h.aeval_eigen dv hU (dec (frob_mem u))] at E
    apply (Ot.of P.t).injective
    show Ot.of P.t (P.x (Fld.res le (tau u))).y =
      Ot.of P.t (1 + orderPolyShift P.t (η u) (P.x (Fld.res le (frob u ^ (Frame.std F' b.A).deg u))).y)
    rw [Frame.deg_std, pow_one, map_add, Ot.of_one, ArtinAllFieldsProofs.YRes2.of_orderPolyShift]
    simp only [h.mul, groupMul_y_eq_algebraMul, Ot.of_algebraMul] at E
    refine ArtinAllFieldsProofs.YRes2.eq_one_add_sum_of_conj ?_ ?_ (η u) E
    · rw [← Ot.of_algebraMul, ← groupMul_y_eq_algebraMul, ← h.mul, mul_inv_cancel, h.one]; simp
    · rw [← Ot.of_algebraMul, ← groupMul_y_eq_algebraMul, ← h.mul, inv_mul_cancel, h.one]; simp
  · intro u hu
    by_cases hd : Deep u
    · have hn : u.place ∉ S'.set := fun a => hu ⟨hd, a⟩
      have z : P.η (F.prime u.place) = 0 := h.η_zero _ fun a => hn (hS ((ArtinAllFieldsProofs.YRes2.mem_iff_of_stable S.isLevel.1.1 _).1 a.2))
      funext i
      simpa [z] using (hηD u hd).1 i
    · exact hη0 u hd
  · intro co
    cases co with
    | t j => exact h.mem (.t j)
    | y g i j => exact h.mem (.y (Fld.res le g) i j)
    | e g j => exact h.mem (.e (Fld.res le g) j)
    | k u i j =>
      show k u i j - (Frame.o n R (.std F' b.A)).k u i j ∈ nonunits R
      by_cases hu : Wild u
      swap
      · rw [hk1 u hu]
        by_cases e : i = j <;> simp [Frame.o, hu, e, Matrix.one_apply]
      obtain ⟨hku, hfl⟩ := hkW u hu
      obtain ⟨β, hβ, hb⟩ := hfl ⟨F.mover u.place, F.mover_mem u.place⟩⁻¹ (by simp [← F.mover_smul])
      have e := congrFun (congrFun (ArtinAllFieldsProofs.YRes2.flag_res (h.uni (F.prime u.place)) hku hβ (ArtinAllFieldsProofs.YRes2.x_res h _) hb) i) j
      simp only [Matrix.map_apply] at e
      have a := (residue_eq_zero_iff _).2 (h.mem (.k (F.prime u.place) i j))
      rw [map_sub, sub_eq_zero] at a
      change residue R (P.k (F.prime u.place) i j) = residue R ((Frame.o n R b).k (F.prime u.place) i j) at a
      rw [e] at a
      refine (residue_eq_zero_iff _).1 ?_
      rw [map_sub, sub_eq_zero, a]
      simp [Frame.o, hu, (ArtinAllFieldsProofs.YRes2.wild_prime (F := F) u.place).2 hu, ArtinAllFieldsProofs.YRes2.up_prime, ArtinAllFieldsProofs.YRes2.mem_iff_of_stable hA]
    | η u i =>
      show η u i - (Frame.o n R (.std F' b.A)).η u i ∈ nonunits R
      by_cases hd : Deep u
      · have le' : P.ηIdeal (F.prime u.place) ≤ maximalIdeal R := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ArtinAllFieldsProofs.YRes2.η_mem h _ j)
        simpa [Frame.o] using le' ((hηD u hd).1 i)
      · simp [hη0 u hd, Frame.o]
theorem IsRes.map (h : IsRes le b P P') (f : R →+* R') [IsLocalHom f] : IsRes le b (P.map f) (P'.map f) := by
  refine ⟨by simp [GPt.map, h.t], fun g => by simp [GPt.map, h.x g], fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨⟨a, d⟩, e⟩ := h.k u hu
    refine ⟨⟨fun i k o => by simp [a i k o], fun i => by simp [d i]⟩, fun g hg => ?_⟩
    obtain ⟨β, hβ, hb⟩ := e g hg
    refine ⟨β.map f, fun i k o => by simp [hβ i k o], ?_⟩
    have := congrArg (fun m : Mat n R => m.map f) hb
    simpa [GPt.map, map_orderMul] using this
  · have := (h.η u hu).map (Matrix.charpoly_monic _) f
    rwa [← Matrix.charpoly_map, ← GPt.mat_map] at this
theorem IsRes.unique (h : IsLocPt (.std F A) S P) (hr : Restricts F' (.std F A) P) (r' : IsRes le (.std F A) P P')
    (r'' : IsRes le (.std F A) P P'') (h' : IsLocPt (.std F' A) S' P') (h'' : IsLocPt (.std F' A) S' P'') : P' = P'' := by
  have ex : P'.x = P''.x := funext fun g => (r'.x g).trans (r''.x g).symm
  refine GPt.ext (r'.t.trans r''.t.symm) ex (funext fun u => ?_) (funext fun u => ?_)
  · by_cases hu : Wild u
    · exact (h.existsUnique_flagAt hu).unique (r'.k u hu) (r''.k u hu)
    · rw [h'.k_tame u hu, h''.k_tame u hu]
  · by_cases hu : Deep u
    · have hd : u.place.IsDeep F.G := ArtinAllFieldsProofs.YRes2.deep_of_le le hu
      rcases hr u.place hd with e | e
      · have z : ∀ {Q : GPt F' n R}, IsRes le (.std F A) P Q → Q.η u = 0 := fun {Q} r => funext fun i => by
          have a := (r.η u hu).1 i
          simpa [e] using a
        rw [z r', z r'']
      · have hf : u.place.IsFrob F.G (Fld.res le (frob u) : 𝔾 p) :=
          ArtinAllFieldsProofs.YRes2.isFrob_of_resDeg le (by simpa using e) (isFrob_frob u)
        have ht : ((Fld.res le (tau u) : F.G) : 𝔾 p) ∈ u.place.I := (Subgroup.mem_inf.1 (isTau_tau (Deep.not_wild hu)).1.1).1
        exact (existsUnique_chartAt h.p_mem (Matrix.charpoly_monic _) (ArtinAllFieldsProofs.YRes2.charpoly_res h _) (ArtinAllFieldsProofs.YRes2.η_mem h _)
          _ hd hf ht).unique (r'.η u hu) (r''.η u hu)
    · rw [h'.η_zero u (fun a => hu a.1), h''.η_zero u (fun a => hu a.1)]
theorem IsRes.ramified (h : IsLocPt (.std F A) S P) (hr : Restricts F' (.std F A) P) (r : IsRes le (.std F A) P P')
    {w : F'.Prime} (hw : Deep w) (hu : ¬ w.place.Unram F.G F'.G) :
    P'.ηIdeal w ≤ maximalIdeal R * P.ηIdeal (F.prime w.place) := by
  classical
  have hd : w.place.IsDeep F.G := ArtinAllFieldsProofs.YRes2.deep_of_le le hw
  obtain ⟨v, hv⟩ : ∃ v, v = F.prime w.place := ⟨_, rfl⟩
  have hu' := hu
  obtain ⟨hspan, u, hu, comp_eq_chart⟩ := r.η w hw
  rw [← hv] at hspan hu comp_eq_chart ⊢
  let m : F.G := ⟨F.mover w.place, F.mover_mem w.place⟩
  have hmv : (m : 𝔾 p) • w.place = v.place := hv ▸ F.mover_smul w.place
  have hvd : v.place.IsDeep F.G := hmv ▸ hd.smul m.2
  have dw : Deep v := hvd
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  rcases hr w.place hd with e0 | e0
  · have := hspan i
    rw [hv, e0] at this
    simp at this
    simp [this]
  obtain ⟨c, hc⟩ : ∃ c, c = (P.mat (frob v)).charpoly := ⟨_, rfl⟩
  rw [← hc] at hu comp_eq_chart
  have cm : c.Monic := hc ▸ Matrix.charpoly_monic _
  have cn : c.natDegree = n + 1 := by rw [hc, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have c0 : IsUnit (c.coeff 0) := by
    refine (isUnit_map_iff (residue R) _).1 ?_
    rw [← coeff_map, hc, ArtinAllFieldsProofs.YRes2.charpoly_res h, coeff_zero_eq_eval_zero]
    simpa using IsUnit.pow (n + 1) (isUnit_one.neg : IsUnit (-1 : ResidueField R))
  obtain ⟨I, hI⟩ : ∃ I, I = P.ηIdeal v := ⟨_, rfl⟩
  have u1 := ArtinAllFieldsProofs.YRes2.eig_one hu.mul (frob_mem v) hu.frob c0
  have htau : u (tau v) - 1 ∈ ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal c I := by
    have e : u (tau v) - 1 = (u (tau v) - chartPolynomial (P.η v) (X ^ (Frame.std F A).deg v)) +
        ∑ i : Fin (n + 1), C (P.η v i) * ((X : R[X]) ^ (Frame.std F A).deg v - 1) ^ i.1 := by
      rw [chartPolynomial]; ring
    rw [e]
    exact add_mem (ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.dvd hu.tau I)
      (sum_mem fun j _ => ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.C_mul (hI ▸ Ideal.subset_span (Set.mem_range_self j)) _)
  have inert {g : F.G} (hg : (g : 𝔾 p) ∈ v.place.I) : u g - 1 ∈ ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal c I :=
    ArtinAllFieldsProofs.YRes2.eig_inertia hu.mul hu.cont u1 hvd.1 (isTau_tau (Deep.not_wild dw)).1 (tau_mem (Deep.not_wild dw)) htau hg
  have dec {g : F.G} (hg : (g : 𝔾 p) ∈ v.place.I) : g ∈ Dec v := v.place.I_le_D hg
  obtain ⟨y, hy, hyp⟩ := (ArtinAllFieldsProofs.YRes2.unram_or_pow (K := F.K) (L := F'.K) hd.1 le (isTau_tau (Deep.not_wild hw)).1).resolve_left hu'
  let y' : F.G := m * ⟨y, (Subgroup.mem_inf.1 hy).2⟩ * m⁻¹
  have hy' : (y' : 𝔾 p) ∈ v.place.I := by
    rw [← hmv]; exact Place.conj_mem_I_smul.2 (Subgroup.mem_inf.1 hy).1
  have eτ : m * Fld.res le (tau w) * m⁻¹ = y' ^ p := by
    rw [show y' ^ p = m * (⟨y, (Subgroup.mem_inf.1 hy).2⟩ : F.G) ^ p * m⁻¹ from conj_pow]
    congr 2
    exact Subtype.ext hyp
  have A1 : u (m * Fld.res le (tau w) * m⁻¹) - 1 ∈ ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal c (maximalIdeal R * I) := by
    rw [eτ]
    obtain ⟨r, hr'⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (u y' - 1) 1
    have e : u (y' ^ p) - 1 = (u (y' ^ p) - u y' ^ p) + ((u y' - 1) * (u y' - 1) * (u y' - 1) ^ (p - 2) + (p : R[X]) * ((u y' - 1) * r)) := by
      have t : u y' ^ p = (u y' - 1) ^ p + 1 + (p : R[X]) * (u y' - 1) * r := by simpa using hr'
      have t2 : (u y' - 1) * (u y' - 1) * (u y' - 1) ^ (p - 2) = (u y' - 1) ^ p := by
        rw [← pow_two, ← pow_add]; congr 1; have := (Fact.out : p.Prime).two_le; omega
      rw [t, t2]; ring
    rw [e]
    refine add_mem (ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.dvd (ArtinAllFieldsProofs.YRes2.eig_pow hu.mul u1 (dec hy') p) _) (add_mem ?_ ?_)
    · refine Ideal.mul_mem_right _ _ (ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.mono ?_ (ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.mul (inert hy') (inert hy')))
      exact Ideal.mul_mono_left (hI ▸ Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ArtinAllFieldsProofs.YRes2.η_mem h v j))
    · have hp : (p : R[X]) ∈ ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal c (maximalIdeal R) := by
        rw [← C_eq_natCast, ← mul_one (C (p : R))]; exact ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.C_mul h.p_mem 1
      exact ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.mul hp (Ideal.mul_mem_right _ _ (inert hy'))
  have hφ : v.place.IsFrob F.G ((m * Fld.res le (frob w) * m⁻¹ : F.G) : 𝔾 p) := by
    rw [← hmv]
    exact (ArtinAllFieldsProofs.YRes2.isFrob_of_resDeg le (by simpa using e0) (isFrob_frob w)).smul m.2
  have A2 : u (m * Fld.res le (frob w) * m⁻¹) - X ∈ ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal c I := by
    obtain ⟨σ, hσ⟩ : ∃ σ : F.G, σ = (frob v)⁻¹ * (m * Fld.res le (frob w) * m⁻¹) := ⟨_, rfl⟩
    have hσI : (σ : 𝔾 p) ∈ v.place.I := by
      rw [hσ]; simpa using (Subgroup.mem_inf.1 ((isFrob_frob v).isFrob_iff.1 hφ)).1
    rw [show m * Fld.res le (frob w) * m⁻¹ = frob v * σ by rw [hσ]; group]
    have e : u (frob v * σ) - X = (u (frob v * σ) - u (frob v) * u σ) + ((u (frob v) - X) * u σ + X * (u σ - 1)) := by ring
    rw [e]
    exact add_mem (ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.dvd (hu.mul _ (frob_mem v) _ (dec hσI)) _)
      (add_mem (Ideal.mul_mem_right _ _ (ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.dvd hu.frob _)) (Ideal.mul_mem_left _ _ (inert hσI)))
  have hg : ((m⁻¹ : F.G) : 𝔾 p) • v.place = w.place := by rw [← hmv]; simp
  have A3 := comp_eq_chart m⁻¹ hg
  rw [inv_inv] at A3
  obtain ⟨z, hz⟩ : ∃ z, z = u (m * Fld.res le (frob w) * m⁻¹) := ⟨_, rfl⟩
  rw [← hz] at A2 A3
  have A4 : ∑ j : Fin (n + 1), C (P'.η w j) * (X - 1) ^ (j : ℕ) ∈ ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal c (maximalIdeal R * I) := by
    have e : ∑ j : Fin (n + 1), C (P'.η w j) * (X - 1) ^ (j : ℕ) = -(u (m * Fld.res le (tau w) * m⁻¹) - chartPolynomial (P'.η w) z) +
        (u (m * Fld.res le (tau w) * m⁻¹) - 1) - ∑ j : Fin (n + 1), C (P'.η w j) * ((z - 1) ^ (j : ℕ) - (X - 1) ^ (j : ℕ)) := by
      simp only [chartPolynomial, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    refine sub_mem (add_mem (neg_mem (ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.dvd A3 _)) A1) (sum_mem fun j _ => ?_)
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (z - 1) (X - 1) (j : ℕ)
    rw [hq, show z - 1 - (X - 1) = z - X by ring, ← mul_assoc]
    refine Ideal.mul_mem_right _ _ (ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.mono ?_ (ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.mul (by simpa using ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.C_mul (c := c) (hspan j) 1) A2))
    rw [hI]
    exact Ideal.mul_mono_left (Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ArtinAllFieldsProofs.YRes2.η_mem h v k))
  exact hI ▸ ArtinAllFieldsProofs.YRes2.VanishingModuloIdeal.basis cm cn A4 i
theorem IsLocPt.exists_flat (h : IsLocPt b S P) : ∃ η, IsLocPt (.std F b.A) S { P with η := η } ∧ ∀ w,
    (P.mat (frob w)).charpoly ∣ chartPolynomial (η w) X - chartPolynomial (P.η w) (X ^ b.deg w) ∧ (∀ i, η w i ∈ P.ηIdeal w) ∧
      (b.deg w = 1 → η w = P.η w) := by
  classical
  have hc (w : F.Prime) : (P.mat (frob w)).charpoly.natDegree = n + 1 := by
    have : Nontrivial R := inferInstance
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have ex (w : F.Prime) : ∃ η' : Fin (n + 1) → R, (P.mat (frob w)).charpoly ∣ chartPolynomial η' X - chartPolynomial (P.η w) (X ^ b.deg w) ∧
      (∀ i, η' i ∈ P.ηIdeal w) ∧ (b.deg w = 1 → η' = P.η w) := by
    have hI (i) : P.η w i ∈ P.ηIdeal w := Ideal.subset_span (Set.mem_range_self i)
    by_cases hd : b.deg w = 1
    · exact ⟨P.η w, by simp [hd], hI, fun _ => rfl⟩
    · obtain ⟨η', h1, h2⟩ := ArtinAllFieldsProofs.YRes2.exists_basis (n := n) (Matrix.charpoly_monic _) (hc w) (P.ηIdeal w)
        (f := ∑ i : Fin (n + 1), Polynomial.C (P.η w i) * (X ^ b.deg w - 1) ^ (i : ℕ))
        (by simp [Polynomial.map_sum, Ideal.Quotient.eq_zero_iff_mem.2 (hI _)])
      exact ⟨η', by simpa [chartPolynomial] using h2, h1, fun e => absurd e hd⟩
  choose η' h1 h2 h3 using ex
  refine ⟨η', ⟨⟨⟨h.one, h.mul, h.cont_y, h.cont_e, h.unr, h.uni, h.k_tame, h.tri, h.tors⟩, fun w hw => ?_, fun w hw => ?_⟩,
    h.p_mem, fun c => ?_⟩, fun w => ⟨h1 w, h2 w, h3 w⟩⟩
  · apply (Ot.of P.t).injective
    show Ot.of P.t (P.x (tau w)).y = Ot.of P.t (1 + orderPolyShift P.t (η' w) (P.x (frob w ^ (Frame.std F b.A).deg w)).y)
    obtain ⟨q, hq⟩ := h1 w
    have e := congrArg (aeval (Ot.of P.t (P.x (frob w)).y)) hq
    rw [chartPolynomial, chartPolynomial, add_sub_add_left_eq_sub, map_sub, map_mul, GPt.mat, Ot.aeval_charpoly, zero_mul, sub_eq_zero,
      ArtinAllFieldsProofs.YRes2.aeval_sum, ArtinAllFieldsProofs.YRes2.aeval_sum, aeval_X, map_pow, aeval_X] at e
    rw [h.chart w hw, map_add, map_add, ArtinAllFieldsProofs.YRes2.of_orderPolyShift, ArtinAllFieldsProofs.YRes2.of_orderPolyShift, ArtinAllFieldsProofs.YRes2.of_x_pow h.toIsFlagged, ← e,
      Frame.deg_std, pow_one]
  · funext i
    have := h2 w i
    show η' w i = 0
    simpa [GPt.ηIdeal, h.η_zero w hw] using this
  · cases c with
    | t j => exact h.mem (.t j)
    | y g i k => exact h.mem (.y g i k)
    | e g j => exact h.mem (.e g j)
    | k v i k => exact h.mem (.k v i k)
    | η w i =>
      have le : P.ηIdeal w ≤ maximalIdeal R := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ArtinAllFieldsProofs.YRes2.η_mem h w j)
      simpa [GPt.coord, Frame.o] using le (h2 w i)
theorem sharp_iff (h : ∀ w, P.η w = 0 ∨ b.deg w = 1) :
    (IsLocPt b S P ↔ IsLocPt (.std F b.A) S P) ∧ (IsRes le b P P' ↔ IsRes le (.std F b.A) P P') := by
  have o : Frame.o n R b = Frame.o n R (.std F b.A) := rfl
  have C (w : F.Prime) : orderPolyShift P.t (P.η w) (P.x (frob w ^ b.deg w)).y =
      orderPolyShift P.t (P.η w) (P.x (frob w ^ (Frame.std F b.A).deg w)).y := by
    rcases h w with e | e
    · simp [e, orderPolyShift]
    · simp [e]
  have C' (w : F.Prime) : chartPolynomial (P.η w) (X ^ b.deg w) = chartPolynomial (P.η w) (X ^ (Frame.std F b.A).deg w) := by
    rcases h w with e | e
    · simp [e, chartPolynomial]
    · simp [e]
  have C'' (w : Place p) (c : R[X]) (φ τ : F.G) (η' : Fin (n + 1) → R) :
      IsChartAt b c (P.η (F.prime w)) w φ τ η' ↔ IsChartAt (.std F b.A) c (P.η (F.prime w)) w φ τ η' := by
    constructor
    · rintro ⟨a, u, hu, e⟩
      exact ⟨a, u, ⟨hu.1, hu.2, hu.3, C' _ ▸ hu.4⟩, e⟩
    · rintro ⟨a, u, hu, e⟩
      exact ⟨a, u, ⟨hu.1, hu.2, hu.3, (C' _).symm ▸ hu.4⟩, e⟩
  refine ⟨⟨fun a => ⟨⟨a.toIsFlagged, fun w d => C w ▸ a.chart w d, a.η_zero⟩, a.p_mem, fun c => o ▸ a.mem c⟩,
    fun a => ⟨⟨a.toIsFlagged, fun w d => (C w).symm ▸ a.chart w d, a.η_zero⟩, a.p_mem, fun c => o.symm ▸ a.mem c⟩⟩,
    ⟨fun r => ⟨r.t, r.x, r.k, fun w d => ?_⟩, fun r => ⟨r.t, r.x, r.k, fun w d => ?_⟩⟩⟩
  · have := (C'' _ _ _ _ _).1 (by simpa only [Fld.prime_place] using r.η w d)
    simpa only [Fld.prime_place] using this
  · have := (C'' _ _ _ _ _).2 (by simpa only [Fld.prime_place] using r.η w d)
    simpa only [Fld.prime_place] using this
end ArtinAllFields.Gal
