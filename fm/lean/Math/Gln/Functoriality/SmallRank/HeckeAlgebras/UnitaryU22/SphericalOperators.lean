import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.AnnihilatorsIdempotents
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.IwahoriSystem
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.LinearAlgebra.CommutingMatrices.CommonEigenvectors
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Functoriality.SmallRank.NumberFields.CMFields.UnramifiedPrimeNotSquare
section
open MvPolynomial NumberField
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.HeckePolynomialMap
open ArithmeticGroupCohomology DerivedPatching.UnitaryDoubleCosetTransport
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {S : Type} [CommRing S]

def jS (D : Shape F) (w : Pl F) : TameTaylorWilesSystems.Gv w 4 →* UUa F := if cP (E := F) w ≠ w then D.j w else 1

theorem jS_of_cP {D : Shape F} {w : Pl F} (h : cP (E := F) w ≠ w) : jS D w = D.j w := if_pos h

def shp (D : Shape F) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) : Shape F := ⟨∅, D.Y ∪ D.Z, J, D.ϖ, ∅, jS D⟩

structure SubLev (D : Shape F) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) : Prop where
  ok : D.Ok
  op : ∀ w, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w 4)) ∧ J w ≤ TameTaylorWilesSystems.Kx w 4
  mx : ∀ w ∉ D.Y ∪ D.Z, J w = TameTaylorWilesSystems.Kx w 4

variable {D : Shape F} {J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)}

theorem shp_spec_of_subLev (h : SubLev D J) : (shp D J).Ok where
  cj := ⟨fun w hw => absurd hw (Finset.notMem_empty w), fun w hw => by
    rcases Finset.mem_union.1 hw with a | a
    · exact ⟨Finset.mem_union_left _ (h.ok.cj.1 w a).1, (h.ok.cj.1 w a).2.1⟩
    · exact ⟨Finset.mem_union_right _ (h.ok.cj.2 w a).1, (h.ok.cj.2 w a).2⟩⟩
  iw := fun w hw => absurd hw (Finset.notMem_empty w)
  mx := fun w hw => h.mx w (by simpa [shp] using hw)
  op := h.op
  unif := h.ok.unif
  idx := fun x hx => absurd hx (Set.notMem_empty x)
  loc := fun w hw => by
    show IsUnitaryLocalEmbedding w (jS D w)
    rw [jS_of_cP hw]; exact h.ok.loc w hw

theorem hy_shp_of_locStr_of_subLev (hS : LocStr) (h : SubLev D J) : Hy (S := S) (shp D J) (fun _ _ => 1) (fun _ _ _ => 1) :=
  ⟨shp_spec_of_subLev h, fun w hw => absurd hw (Finset.notMem_empty w), fun _ _ => ⟨rfl, fun _ _ _ _ => by simp⟩, hS⟩

theorem lv_triv_shp : IwahoriSystemLevel (Level.triv S (unitaryProductLevel₃ J)) (shp D J) (fun _ _ => 1) := ⟨rfl, fun k => by simp only [Finset.prod_const_one]; rfl⟩

theorem dbl_map {H 𝒢 : Type} [Group H] [Group 𝒢] (j : H →* 𝒢) (Kw : Subgroup H) (δ : H)
    (hf : (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite) :
    MonoidAlgebra.mapDomain j (dbl S (MonoidHom.id H) Kw δ) = dbl S j Kw δ := by
  rw [dbl, dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
  show (MonoidAlgebra.mapDomainAlgHom S S j) _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => MonoidAlgebra.mapDomain_single

theorem orbit_fin' {H : Type} [Group H] (K : Subgroup H) (δ : H) (hf : Finite (K ⧸ TameTaylorWilesSystems.cap K K δ)) :
    (MulAction.orbit K (δ : H ⧸ K)).Finite := by
  refine (Set.finite_range fun x : K ⧸ TameTaylorWilesSystems.cap K K δ => (((Quotient.out x : K) : H) * δ : H ⧸ K)).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨QuotientGroup.mk k, ?_⟩
  have h1 := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := TameTaylorWilesSystems.cap K K δ) k))
  obtain ⟨c, hc, hc'⟩ := Subgroup.mem_subgroupOf.1 h1
  refine QuotientGroup.eq.2 ?_
  have e : ((Quotient.out (QuotientGroup.mk (s := TameTaylorWilesSystems.cap K K δ) k) : K) : H)⁻¹ * (k : H) = δ * c * δ⁻¹ := by
    simpa using hc'.symm
  have : (((Quotient.out (QuotientGroup.mk (s := TameTaylorWilesSystems.cap K K δ) k) : K) : H) * δ)⁻¹ * ((k : H) * δ) = c := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc _ (k : H), e]; group
  change _ * ((k : H) * δ) ∈ K
  rw [this]; exact hc

theorem maximalCompact_eq_integralGL (w : Pl F) : TameTaylorWilesSystems.Kx w 4 = SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := by
  unfold TameTaylorWilesSystems.Kx TameTaylorWilesSystems.Par SymplecticTransfer.IntegralGLSubgroup
  congr 1; ext g
  simp [SymplecticTransfer.IsIntegralMatrix₃]
  constructor
  · intro h; exact ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩
  · intro h i j; exact ⟨h.1 i j, h.2 i j⟩

def dq (S : Type) [CommRing S] (D : Shape F) (w : Pl F) (m : ℕ) : MonoidAlgebra S (UUa F) :=
  dbl S (jS D w) (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 m))

section good
variable (hS : LocStr) (hG : LocGlob) (hC : LocComm) (h : SubLev D J) {w w' : Pl F} (hw : cP (E := F) w ≠ w) (hZ : w ∉ D.Y ∪ D.Z)
include hS hG hC h hw hZ

theorem sphericalOperator_sub_hk_mem_ideal (m : ℕ) : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 m) : TameTaylorWilesSystems.Gv w 4 ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin 4))).Finite ∧
    dq S D w m - (Level.triv S (unitaryProductLevel₃ J)).hk (jS D w) (J w) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 m)) ∈
      (Level.triv S (unitaryProductLevel₃ J)).ideal := by
  have H := hy_shp_of_locStr_of_subLev (S := S) hS h
  have hL := lv_triv_shp (S := S) (D := D) (J := J)
  have hZ' : w ∉ (shp D J).Z := hZ
  have hd := dominant_diagonalPowerOnSet (h.ok.unif w) m
  have loc := loc_lev H hL hw hZ'
  have hK := res_K H hL hw hZ'
  have hK' : ((Level.triv S (unitaryProductLevel₃ J)).res ((shp D J).j w)).K = TameTaylorWilesSystems.Kx w 4 := hK.trans (h.mx w hZ)
  have hc := hC F w 4 S _ _ loc _ _ (isDom_of_dominant hd) (isDom_of_dominant hd)
  have d := hc.2.2.2.2.2 hK' (MonoidHom.ext fun _ => rfl)
  have dm := (hG _ _ _ _ ((shp D J).j w) (dec H hL hw hZ')).1 _ d
  have hf0 := orbit_fin' _ _ hc.1
  rw [hK'.trans (maximalCompact_eq_integralGL w)] at hf0
  refine ⟨hf0, ?_⟩
  have e1 := hk_eq hG H hL hw hZ' (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 m))
  have e2 := dbl_map (S := S) ((shp D J).j w) (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) _ hf0
  have e3 := map_sub (MonoidAlgebra.mapDomainAlgHom S S ((shp D J).j w))
    (((Level.triv S (unitaryProductLevel₃ J)).res ((shp D J).j w)).hk (MonoidHom.id _) ((Level.triv S (unitaryProductLevel₃ J)).res ((shp D J).j w)).K (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 m)))
    (dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 m)))
  have dm2 : (MonoidAlgebra.mapDomainAlgHom S S ((shp D J).j w)) _ ∈ _ := dm
  rw [e3] at dm2
  have e1' : (Level.triv S (unitaryProductLevel₃ J)).hk ((shp D J).j w) ((shp D J).J w) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 m)) =
      (MonoidAlgebra.mapDomainAlgHom S S ((shp D J).j w)) _ := e1
  have e2' : (MonoidAlgebra.mapDomainAlgHom S S ((shp D J).j w)) _ = dbl S ((shp D J).j w) (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) _ := e2
  rw [← e1', e2'] at dm2
  have := neg_mem dm2
  rwa [neg_sub] at this

theorem sphericalOperator_mem_hecke (m : ℕ) : dq S D w m ∈ (Level.triv S (unitaryProductLevel₃ J)).hecke := fun x hx => by
  have h1 := op_hecke hG hC (hy_shp_of_locStr_of_subLev (S := S) hS h) lv_triv_shp hw (show w ∉ (shp D J).Z from hZ) (dominant_diagonalPowerOnSet (h.ok.unif w) m) x hx
  have h2 := Ideal.mul_mem_left _ x (sphericalOperator_sub_hk_mem_ideal (S := S) hS hG hC h hw hZ m).2
  rw [mul_sub] at h2
  have h1' : x * (Level.triv S (unitaryProductLevel₃ J)).hk (jS D w) (J w) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 m)) ∈ _ := h1
  simpa using add_mem h2 h1'

omit hw hZ in
theorem sphericalOperator_comm (hw : cP (E := F) w ≠ w) (hZ : w ∉ D.Y ∪ D.Z) (hw' : cP (E := F) w' ≠ w') (hZ' : w' ∉ D.Y ∪ D.Z) (m m' : ℕ) :
    dq S D w m * dq S D w' m' - dq S D w' m' * dq S D w m ∈ (Level.triv S (unitaryProductLevel₃ J)).ideal := by
  have c := op_all hG hC (hy_shp_of_locStr_of_subLev (S := S) hS h) lv_triv_shp hw (show w ∉ (shp D J).Z from hZ) hw' (show w' ∉ (shp D J).Z from hZ')
    (h.ok.unif w) (h.ok.unif w') m m'
  have a := (sphericalOperator_sub_hk_mem_ideal (S := S) hS hG hC h hw hZ m).2
  have b := (sphericalOperator_sub_hk_mem_ideal (S := S) hS hG hC h hw' hZ' m').2
  have ha := sphericalOperator_mem_hecke (S := S) hS hG hC h hw hZ m
  have hb := sphericalOperator_mem_hecke (S := S) hS hG hC h hw' hZ' m'
  have c' : (Level.triv S (unitaryProductLevel₃ J)).hk (jS D w) (J w) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 m)) *
      (Level.triv S (unitaryProductLevel₃ J)).hk (jS D w') (J w') (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w') (TameTaylorWilesSystems.firstS 4 m')) -
      (Level.triv S (unitaryProductLevel₃ J)).hk (jS D w') (J w') (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w') (TameTaylorWilesSystems.firstS 4 m')) *
      (Level.triv S (unitaryProductLevel₃ J)).hk (jS D w) (J w) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 m)) ∈ _ := c
  generalize (Level.triv S (unitaryProductLevel₃ J)).hk (jS D w) (J w) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 m)) = A0 at *
  generalize (Level.triv S (unitaryProductLevel₃ J)).hk (jS D w') (J w') (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w') (TameTaylorWilesSystems.firstS 4 m')) = B0 at *
  generalize dq S D w m = A at *
  generalize dq S D w' m' = B at *
  have e : A * B - B * A = (A - A0) * B + A0 * (B - B0) + (A0 * B0 - B0 * A0) - B0 * (A - A0) - (B - B0) * A := by
    noncomm_ring
  rw [e]
  exact sub_mem (sub_mem (add_mem (add_mem (hb _ a) (Ideal.mul_mem_left _ _ b)) c') (Ideal.mul_mem_left _ _ a)) (ha _ b)
end good

theorem comm_dec {H 𝒢 : Type} [Group H] [Group 𝒢] (K₀ : Subgroup 𝒢) (j : H →* 𝒢) (o₁ : MonoidAlgebra S H)
    (ho : MonoidAlgebra.mapDomain j o₁ ∈ (Level.triv S K₀).hecke) (x : 𝒢) (k₀ : H) (hk : j k₀ ∈ K₀)
    (hc : ∀ h, Commute (x * (j k₀)⁻¹) (j h)) :
    MonoidAlgebra.single x 1 * MonoidAlgebra.mapDomain j o₁ - MonoidAlgebra.mapDomain j o₁ * MonoidAlgebra.single x 1 ∈
      (Level.triv S K₀).ideal := by
  have hy' : ∀ o, MonoidAlgebra.single (x * (j k₀)⁻¹) (1 : S) * (MonoidAlgebra.mapDomainAlgHom S S j) o =
      (MonoidAlgebra.mapDomainAlgHom S S j) o * MonoidAlgebra.single (x * (j k₀)⁻¹) 1 := fun o => by
    induction o using MonoidAlgebra.induction_linear with
    | zero => simp
    | add s t hs ht => rw [map_add, mul_add, add_mul, hs, ht]
    | single h c =>
      have : (MonoidAlgebra.mapDomainAlgHom S S j) (MonoidAlgebra.single h c) = MonoidAlgebra.single (j h) c :=
        MonoidAlgebra.mapDomain_single
      rw [this, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, (hc h).eq, one_mul, mul_one]
  have hy : MonoidAlgebra.single (x * (j k₀)⁻¹) (1 : S) * MonoidAlgebra.mapDomain j o₁ =
      MonoidAlgebra.mapDomain j o₁ * MonoidAlgebra.single (x * (j k₀)⁻¹) 1 := hy' o₁
  clear hy'
  have hu : MonoidAlgebra.single (j k₀) (1 : S) - 1 ∈ (Level.triv S K₀).ideal :=
    Ideal.subset_span ⟨⟨j k₀, hk⟩, rfl⟩
  have hx : MonoidAlgebra.single x (1 : S) = MonoidAlgebra.single (x * (j k₀)⁻¹) 1 * MonoidAlgebra.single (j k₀) 1 := by
    rw [MonoidAlgebra.single_mul_single]; simp
  generalize MonoidAlgebra.mapDomain j o₁ = m at *
  generalize MonoidAlgebra.single (j k₀) (1 : S) = u at *
  generalize MonoidAlgebra.single (x * (j k₀)⁻¹) (1 : S) = y at *
  have e : m * (y * u) = y * (m * u) := by rw [← mul_assoc, ← hy, mul_assoc]
  have e2 : y * u * m - m * (y * u) = y * ((u - 1) * m - m * (u - 1)) := by rw [e]; noncomm_ring
  rw [hx, e2]
  exact Ideal.mul_mem_left _ _ (sub_mem (ho _ hu) (Ideal.mul_mem_left _ _ hu))

section cent
variable (hS : LocStr) (hG : LocGlob) (hC : LocComm) (h : SubLev D J) {w : Pl F} (hw : cP (E := F) w ≠ w) (hZ : w ∉ D.Y ∪ D.Z)
include hS hG hC h hw hZ

theorem sphericalOperator_mem_cent (m : ℕ) : dq S D w m ∈ ShrunkenLevelCoefficientChange.heckeCentraliser (S := S) (unitaryProductLevel₃ J) (unitaryProductLevel₃ D.J) := by
  refine ⟨sphericalOperator_mem_hecke hS hG hC h hw hZ m, fun x hx => ?_⟩
  have h₂ : SubLev D D.J := ⟨h.ok, h.ok.op, h.ok.mx⟩
  have H₂ := hy_shp_of_locStr_of_subLev (S := S) hS h₂
  have H := hy_shp_of_locStr_of_subLev (S := S) hS h
  have hZ' : w ∉ (shp D J).Z := hZ
  have hZ₂ : w ∉ (shp D D.J).Z := hZ
  obtain ⟨τ, ht⟩ := exists_conjugatePlaceDuality hS w
  obtain ⟨k₀, hk, hc⟩ := dec H₂ (lv_triv_shp (S := S)) hw hZ₂ x hx
  have hk₂ : k₀ ∈ D.J w := (j_mem H₂ hw hZ₂ ht k₀).1 hk
  have hk₁ : (shp D J).j w k₀ ∈ unitaryProductLevel₃ J := (j_mem H hw hZ' ht k₀).2 (by
    show k₀ ∈ J w
    rw [h.mx w hZ]; rwa [h.ok.mx w hZ] at hk₂)
  have e := dbl_map (S := S) (jS D w) (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) _ (sphericalOperator_sub_hk_mem_ideal (S := S) hS hG hC h hw hZ m).1
  have hh := sphericalOperator_mem_hecke (S := S) hS hG hC h hw hZ m
  rw [dq, ← e] at hh ⊢
  exact comm_dec _ _ _ hh x k₀ hk₁ hc
end cent
end DerivedPatching.HeckePolynomialMap
end
end
section
open MvPolynomial NumberField
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.HeckePolynomialMap
open ArithmeticGroupCohomology DerivedPatching.UnitaryDoubleCosetTransport
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {S : Type} [CommRing S]

structure Mid (L : Level S (UUa F)) (K₀ K : Subgroup (UUa F)) : Prop where
  h0 : K₀ ≤ L.K
  h1 : L.K ≤ K
  tr : ∀ k (hk : k ∈ K₀), L.χ ⟨k, h0 hk⟩ = 1

variable {L : Level S (UUa F)} {K₀ K : Subgroup (UUa F)}

theorem Mid.ideal_le (h : Mid L K₀ K) : (Level.triv S K₀).ideal ≤ L.ideal := ShrunkenLevelCoefficientChange.triv_ideal_le L h.h0 h.tr

theorem mid_triv {K₁ : Subgroup (UUa F)} (h0 : K₀ ≤ K₁) (h1 : K₁ ≤ K) : Mid (Level.triv S K₁) K₀ K := ⟨h0, h1, fun _ _ => rfl⟩

theorem Mid.act {I : Type} (h : Mid L K₀ K) (hA : ActMk) (o : I → MonoidAlgebra S (UUa F))
    (hc : ∀ i, o i ∈ ShrunkenLevelCoefficientChange.heckeCentraliser (S := S) K₀ K) (hm : ∀ i j, o i * o j - o j * o i ∈ (Level.triv S K₀).ideal) :
    ∃ a : L.Act (MvPolynomial I S), a.op = polyOp o ∧ ∀ i, a.op (X i) = o i :=
  (hA S _ I L).1 o (fun i => ShrunkenLevelCoefficientChange.hecke_of_comm L fun k => h.ideal_le ((hc i).2 _ (h.h1 k.2)))
    (fun i j => h.ideal_le (hm i j))

theorem Mid.comm {I : Type} (h : Mid L K₀ K) (o : I → MonoidAlgebra S (UUa F)) (hc : ∀ i, o i ∈ ShrunkenLevelCoefficientChange.heckeCentraliser (S := S) K₀ K)
    (t : MvPolynomial I S) {k : UUa F} (hk : k ∈ K) :
    polyOp o t * MonoidAlgebra.single k 1 - MonoidAlgebra.single k 1 * polyOp o t ∈ L.ideal := by
  have := (ShrunkenLevelCoefficientChange.polyOp_mem _ o hc t).2 k hk
  have := h.ideal_le (neg_mem this)
  rwa [neg_sub] at this

theorem hk_eq_triv_hk_of_mid (h : Mid L K₀ K) {H : Type} [Group H] (j : H →* UUa F) (Jw : Subgroup H) (δ : H)
    (hj : ∀ y ∈ Jw, j y ∈ K₀) : L.hk j Jw δ = (Level.triv S K₀).hk j Jw δ := by
  refine finsum_congr fun x => ?_
  have hx : j (x.out : Jw)⁻¹.val ∈ K₀ := hj _ (by simp)
  have e1 : L.chi (j (x.out : Jw)⁻¹.val) = 1 := by
    rw [Level.chi, dif_pos (h.h0 hx), h.tr _ hx]; rfl
  have e2 : (Level.triv S K₀).chi (j (x.out : Jw)⁻¹.val) = 1 := by
    rw [Level.chi]; exact (dif_pos hx).trans rfl
  rw [e1, e2]

variable {D : Shape F} {J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)}

theorem Mid.dq (hS : LocStr) (hG : LocGlob) (hC : LocComm) (hs : SubLev D J) (h : Mid L (unitaryProductLevel₃ J) K) {w : Pl F}
    (hw : cP (E := F) w ≠ w) (hZ : w ∉ D.Y ∪ D.Z) (i : ℕ) :
    dq S D w i - L.hk (jS D w) (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 i)) ∈ L.ideal := by
  have H := hy_shp_of_locStr_of_subLev (S := S) hS hs
  obtain ⟨τ, ht⟩ := exists_conjugatePlaceDuality hS w
  have hj : ∀ y ∈ TameTaylorWilesSystems.Kx w 4, jS D w y ∈ unitaryProductLevel₃ J := fun y hy => (j_mem H hw (show w ∉ (shp D J).Z from hZ) ht y).2 (by
    show y ∈ J w
    rwa [hs.mx w hZ])
  rw [hk_eq_triv_hk_of_mid h (jS D w) (TameTaylorWilesSystems.Kx w 4) _ hj]
  have := (sphericalOperator_sub_hk_mem_ideal (S := S) hS hG hC hs hw hZ i).2
  rw [hs.mx w hZ] at this
  exact h.ideal_le this
end DerivedPatching.HeckePolynomialMap
end
end
section
open MvPolynomial NumberField LocalLiftingRing CharactersWithLocalConditions IsLocalRing
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.HeckePolynomialMap
open ArithmeticGroupCohomology DerivedPatching.UnitaryDoubleCosetTransport
variable {l : ℕ} [Fact l.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}

theorem hpoly_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (n c : ℕ) (t : ℕ → R) :
    (UnitarySimilitudeShimura.hpoly n c t).map f = UnitarySimilitudeShimura.hpoly n c fun i => f (t i) := by
  simp [UnitarySimilitudeShimura.hpoly, Polynomial.map_sum]

theorem dies_ker_of_semilinear_equiv₂ {T T' R' M M' : Type} [CommRing T] [CommRing T'] [CommRing R'] [AddCommGroup M] [Module T M] [AddCommGroup M']
    [Module T' M'] (r : T →+* R') (φ : T' →+* T) (β : M' ≃+ M) (hβ : ∀ t x, β (t • x) = φ t • β x)
    (h : LocalisationVanishes (RingHom.ker (r.comp φ)) M') : LocalisationVanishes (RingHom.ker r) M := by
  obtain ⟨t', ht', hk⟩ := h
  refine ⟨φ t', fun h0 => ht' h0, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := β.surjective x
  rw [← hβ, hk, map_zero]

def actCompAlgHom {S T T' 𝒢 : Type} [CommRing S] [CommRing T] [CommRing T'] [Group 𝒢] [Algebra S T] [Algebra S T'] {L : Level S 𝒢}
    (a : L.Act T) (θ : T' →ₐ[S] T) : L.Act T' where
  op t := a.op (θ t)
  mem t := a.mem _
  add s t := by rw [map_add]; exact a.add _ _
  mul s t := by rw [map_mul]; exact a.mul _ _
  alg s := by rw [AlgHom.commutes]; exact a.alg _

theorem coef_semi {S T T' Γ 𝒢 : Type} [CommRing S] [CommRing T] [CommRing T'] [Group Γ] [Group 𝒢] [Algebra S T] [Algebra S T']
    {L : Level S 𝒢} (a : L.Act T) (a' : L.Act T') (φ : T' →+* T) (h : ∀ t, a'.op t - a.op (φ t) ∈ L.ideal)
    (Nm : Type) [AddCommGroup Nm] [Module S Nm] (ι : Γ →* 𝒢) (n : ℕ) :
    ∃ β : coh a' Nm ι n ≃+ coh a Nm ι n, ∀ t x, β (t • x) = φ t • β x := by
  obtain ⟨β, -, hβ⟩ := semi_eqv (coef a' Nm ι) (coef a Nm ι) (AddEquiv.refl (L.sub Nm)) (fun _ _ => rfl) n
  exact ⟨β, fun t x => hβ t (φ t) (fun f => Subtype.ext (Level.Act.congr Nm (h t) f.2)) x⟩

variable (R : UnitaryCohomologyData F E q N m)

abbrev SphericalVariableIndex : Type := Gd F R.B × Fin 4
abbrev SphericalPolynomialRing : Type := MvPolynomial (SphericalVariableIndex R) (Aco E q N m)

variable {R} in
theorem mem_I (hOk : R.Ok) (x : SphericalVariableIndex R) : (x.1.1, x.2.val + 1) ∈ R.D.I :=
  hOk.full.1 _ x.1.2.1 x.1.2.2 _ (by omega) (by have := x.2.2; omega)

variable {R} in
def incl (hOk : R.Ok) : SphericalPolynomialRing R →ₐ[Aco E q N m] R.T := aeval fun x => X ⟨_, mem_I hOk x⟩

variable {R} in
def rr (hOk : R.Ok) : SphericalPolynomialRing R →+* kl l := R.res.comp (incl hOk).toRingHom

def yy (u : Pl F) (i : ℕ) : SphericalVariableIndex R ⊕ Unit :=
  if h : u ∉ R.B ∧ cP (E := F) u ≠ u then .inl (⟨u, h⟩, ⟨(i - 1) % 4, Nat.mod_lt _ (by norm_num)⟩) else .inr ()

def th : MvPolynomial (SphericalVariableIndex R ⊕ Unit) (Aco E q N m) →ₐ[Aco E q N m] SphericalPolynomialRing R := aeval (Sum.elim X fun _ => 1)

variable {R} in
theorem sphericalSeq_eq_res_seqAt (hOk : R.Ok) {u : Pl F} (hu : u ∉ R.B) (i : ℕ) :
    systemSequenceOfVariables (yy R u) ((rr hOk).comp (th R).toRingHom) i = R.res (seqAt (D := R.D) X u i) := by
  have hI : ∀ x ∈ R.D.I, cP (E := F) x.1 ≠ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 4 := fun x hx => (hOk.ok.idx x hx).2
  unfold systemSequenceOfVariables seqAt
  by_cases h1 : 1 ≤ i ∧ i ≤ 4
  · rw [if_pos h1]
    by_cases hs : cP (E := F) u ≠ u
    · have hm : (u, i) ∈ R.D.I := hOk.full.1 u hu hs i h1.1 h1.2
      rw [yy, dif_pos ⟨hu, hs⟩, dif_pos hm]
      show R.res (incl hOk (th R (X _))) = _
      rw [th, aeval_X, Sum.elim_inl, incl, aeval_X]
      congr 2
      exact Subtype.ext (Prod.ext rfl (by show (i - 1) % 4 + 1 = i; omega))
    · have hm : (u, i) ∉ R.D.I := fun h => hs (hI _ h).1
      rw [yy, dif_neg (fun h => hs h.2), dif_neg hm, map_one]
      show R.res (incl hOk (th R (X _))) = 1
      rw [th, aeval_X, Sum.elim_inr, map_one, map_one]
  · have hm : (u, i) ∉ R.D.I := fun h => h1 (hI _ h).2
    rw [if_neg h1, dif_neg hm, map_one]

variable {R} in
theorem heckePolynomial_spherical_eq_map_res (hOk : R.Ok) {u w : Pl F} (hu : u ∉ R.B) (hq : LocalGlobalTorsion.qw w = LocalGlobalTorsion.qw u) :
    UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) (systemSequenceOfVariables (yy R u) ((rr hOk).comp (th R).toRingHom)) = (R.hp u).map R.res := by
  rw [UnitaryCohomologyData.hp, hpoly_map, hq]
  congr 1
  funext i
  exact sphericalSeq_eq_res_seqAt hOk hu i

def LowAt (l : ℕ) [Fact l.Prime] (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F] (E : Cf l) : Prop :=
  ∀ (A I : Type) [CommRing A] [Algebra (OE E) A] (L : Level A (UUa F)) (a : L.Act (MvPolynomial I A)) (V : Finset (Pl F)) j ϖ y
  (r : MvPolynomial I A →+* kl l) (Nm : Type) [AddCommGroup Nm] [Module A Nm],
  FinLocA E A → OpenOff L V → SphVar a V j ϖ y → GenAt V y r → (∀ o : OE E, r (C (algebraMap _ A o)) = rs E o) →
  IsArtinian A Nm → IsNoetherian A Nm → ∀ n < 4 * Fintype.card (AutomorphicRepresentationsGL.CP F), LocalisationVanishes (RingHom.ker r) (coh a Nm (unitaryRationalToAdelic F) n)

variable {R}
theorem notMem_union_of_notMem_badPlaces (hOk : R.Ok) {w : Pl F} (h : w ∉ R.B) : w ∉ R.D.Y ∪ R.D.Z := fun h' => h (hOk.sub.1 h')

section low
variable (hA : ActMk) (hS : LocStr) (hG : LocGlob) (hC : LocComm) (hOk : R.Ok) {J₀ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)}
  (hs : SubLev R.D J₀)
include hA hS hG hC hs

theorem low (hLow : LowAt l F E) (L' : Level (Aco E q N m) (UUa F)) (h : Mid L' (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J))
    (hO : OpenOff L' R.B) (fl : FinLocA E (Aco E q N m)) (hrO : ∀ o : OE E, rr hOk (C (algebraMap _ _ o)) = rs E o)
    (a : L'.Act (SphericalPolynomialRing R)) (z : Pl F → Pl F) (hzz : ∀ w, z (z w) = w) (hzB : ∀ w, w ∉ R.B → z w ∉ R.B)
    (hzs : ∀ w, cP (E := F) w ≠ w → cP (E := F) (z w) ≠ z w) (hzo : ∀ p w, w ∈ UnitaryTraceFormula.ovP F p → z w ∈ UnitaryTraceFormula.ovP F p)
    (hzq : ∀ w, LocalGlobalTorsion.qw (z w) = LocalGlobalTorsion.qw w) (ha : ∀ x : SphericalVariableIndex R, a.op (X x) = dq _ R.D (z x.1.1) (x.2.val + 1))
    (Nm : Type) [AddCommGroup Nm] [Module (Aco E q N m) Nm] (hAr : IsArtinian (Aco E q N m) Nm)
    (hNo : IsNoetherian (Aco E q N m) Nm) (n : ℕ) (hn : n < 4 * Fintype.card (AutomorphicRepresentationsGL.CP F)) :
    LocalisationVanishes (RingHom.ker (rr hOk)) (coh a Nm (unitaryRationalToAdelic F) n) := by
  have gz : ∀ x : SphericalVariableIndex R, z x.1.1 ∉ R.D.Y ∪ R.D.Z ∧ cP (E := F) (z x.1.1) ≠ z x.1.1 := fun x =>
    ⟨notMem_union_of_notMem_badPlaces hOk (hzB _ x.1.2.1), hzs _ x.1.2.2⟩
  let o' : SphericalVariableIndex R ⊕ Unit → MonoidAlgebra (Aco E q N m) (UUa F) := Sum.elim (fun x => a.op (X x)) fun _ => 1
  have hc : ∀ i, o' i ∈ ShrunkenLevelCoefficientChange.heckeCentraliser (S := Aco E q N m) (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J) := by
    rintro (x | -)
    · show a.op (X x) ∈ _
      rw [ha]; exact sphericalOperator_mem_cent hS hG hC hs (gz x).2 (gz x).1 _
    · exact one_mem _
  have hm : ∀ i j, o' i * o' j - o' j * o' i ∈ (Level.triv (Aco E q N m) (unitaryProductLevel₃ J₀)).ideal := by
    rintro (x | -) (y | -)
    · show a.op (X x) * a.op (X y) - a.op (X y) * a.op (X x) ∈ _
      rw [ha, ha]; exact sphericalOperator_comm hS hG hC hs (gz x).2 (gz x).1 (gz y).2 (gz y).1 _ _
    all_goals simp [o']
  obtain ⟨a', -, h2⟩ := h.act hA o' hc hm
  have hv : SphVar a' R.B (jS R.D) R.D.ϖ fun w => yy R (z w) := fun w hw hsp => by
    refine ⟨by rw [jS_of_cP hsp]; exact hOk.ok.loc w hsp, hOk.ok.unif w, fun i i1 i4 => ?_⟩
    have e0 : yy R (z w) i = .inl (⟨z w, ⟨hzB w hw, hzs w hsp⟩⟩, ⟨(i - 1) % 4, Nat.mod_lt _ (by norm_num)⟩) :=
      dif_pos ⟨hzB w hw, hzs w hsp⟩
    show a'.op (X (yy R (z w) i)) - _ ∈ _
    rw [e0, h2]
    show a.op (X _) - _ ∈ _
    rw [ha]
    have e : z (z w) = w := hzz w
    simp only [e]
    rw [show (i - 1) % 4 + 1 = i by omega]
    exact h.dq hS hG hC hs hsp (notMem_union_of_notMem_badPlaces hOk hw) i
  have hg : GenAt R.B (fun w => yy R (z w)) ((rr hOk).comp (th R).toRingHom) := fun B' => by
    obtain ⟨p, hp, hpB, hd, hw⟩ := hOk.gen B'
    refine ⟨p, hp, hpB, hd, fun w hwo => ⟨(hw w hwo).1, ?_⟩⟩
    obtain ⟨hB, α, g, e⟩ := hw (z w) (hzo p w hwo)
    exact ⟨α, g, (heckePolynomial_spherical_eq_map_res hOk hB (hzq w).symm).trans e⟩
  have d := hLow _ _ L' a' R.B (jS R.D) R.D.ϖ _ _ Nm fl hO hv hg (fun o => by
    show rr hOk (th R (C _)) = _
    rw [← hrO o, th, aeval_C]; rfl) hAr hNo n hn
  have hh : ∀ t, a'.op t - a.op (th R t) ∈ L'.ideal := (hA _ _ _ L').2.1 a' (actCompAlgHom a (th R)) (by
    rintro (x | -)
    · show a'.op _ - a.op (th R _) ∈ _
      rw [h2, th, aeval_X]
      simp [o']
    · show a'.op _ - a.op (th R _) ∈ _
      rw [h2, th, aeval_X]
      have := neg_mem (a.alg 1)
      rw [map_one, map_one, neg_sub] at this
      exact this)
  obtain ⟨β, hβ⟩ := coef_semi a a' (th R).toRingHom hh Nm (unitaryRationalToAdelic F) n
  exact dies_ker_of_semilinear_equiv₂ (rr hOk) (th R).toRingHom β hβ d
end low
end DerivedPatching.HeckePolynomialMap
end
end
section
open MvPolynomial NumberField LocalLiftingRing CharactersWithLocalConditions IsLocalRing
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.HeckePolynomialMap
open ArithmeticGroupCohomology DerivedPatching.UnitaryDoubleCosetTransport
variable {l : ℕ} [Fact l.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}

theorem fin_of_kill {O M Q : Type} [CommRing O] [AddCommGroup M] [Module O M] [Module.Finite O M] [AddCommGroup Q] (p : M →+ Q)
    (hp : Function.Surjective p) (I : Ideal O) [Finite (O ⧸ I)] (h : ∀ o ∈ I, ∀ x : M, p (o • x) = 0) : Finite Q := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' O M
  refine Finite.of_surjective (fun x : Fin n → O ⧸ I => p (f fun i => Quotient.out (x i))) fun y => ?_
  obtain ⟨y, rfl⟩ := hp y
  obtain ⟨v, rfl⟩ := hf y
  refine ⟨fun i => Ideal.Quotient.mk I (v i), ?_⟩
  have e : ∀ w : Fin n → O, (∀ i, w i ∈ I) → p (f w) = 0 := fun w hw => by
    rw [pi_eq_sum_univ w, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    exact h _ (hw i) _
  have := e (fun i => Quotient.out (Ideal.Quotient.mk I (v i)) - v i) fun i => by
    rw [← Ideal.Quotient.eq]
    exact Ideal.Quotient.mk_out _
  have e2 : (fun i => Quotient.out (Ideal.Quotient.mk I (v i)) - v i) = (fun i => Quotient.out (Ideal.Quotient.mk I (v i))) - v := rfl
  rw [e2, map_sub, map_sub, sub_eq_zero] at this
  exact this

theorem finite_quotient_of_finite_mod_pow {O A : Type} [CommRing O] [IsNoetherianRing O] [CommRing A] [Algebra O A] [Module.Finite O A] (Nd : Ideal A)
    (ϖ : O) (c : ℕ) [Finite (O ⧸ Ideal.span {ϖ ^ c})] : Finite (QuotientByPowerSMul Nd (algebraMap O A ϖ) c) := by
  have f1 : Module.Finite O Nd := Module.Finite.of_injective (Nd.subtype.restrictScalars O) Subtype.val_injective
  refine fin_of_kill (O := O) (M := Nd) (Submodule.mkQ (Ideal.span {algebraMap O A ϖ ^ c} • ⊤ : Submodule A Nd)).toAddMonoidHom
    (Submodule.mkQ_surjective _) (Ideal.span {ϖ ^ c}) fun o ho y => ?_
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ho
  show Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  have e : (ϖ ^ c * b) • y = (algebraMap O A ϖ ^ c) • (algebraMap O A b • y) := by
    rw [smul_smul, ← map_pow, ← map_mul, algebraMap_smul]
  rw [e]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial

theorem rk_ex {A J K : Type} [CommRing A] [IsLocalRing A] [CommRing K] (r : MvPolynomial J A →+* K)
    (h : ∀ a ∈ maximalIdeal A, r (C a) = 0) :
    ∃ rk : MvPolynomial J (ResidueField A) →+* K, ∀ t, r t = rk (MvPolynomial.map (residue A) t) := by
  let ψ : ResidueField A →+* K := Ideal.Quotient.lift (maximalIdeal A) (r.comp C) h
  refine ⟨eval₂Hom ψ fun x => r (X x), fun t => ?_⟩
  have : r = (eval₂Hom ψ fun x => r (X x)).comp (MvPolynomial.map (residue A)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, MvPolynomial.map_C, coe_eval₂Hom, eval₂_C]
      rfl
    · simp
  exact congrArg (fun f : MvPolynomial J A →+* K => f t) this

variable (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (h1 : ‖(ϖ : Ql l)‖ < 1) (h2 : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o)
include h1 h2

theorem ker_residue_eq_span_uniformizer : RingHom.ker (rs E) = Ideal.span {ϖ} := by
  ext x
  rw [RingHom.mem_ker, residue_eq_zero_iff_norm_lt_one₃, Ideal.mem_span_singleton]
  exact ⟨h2 x, fun h => (norm_of_dvd h).trans_lt h1⟩

include fd
theorem fin_quot (c : ℕ) : Finite (OE E ⧸ Ideal.span {ϖ ^ c}) := by
  have h3 : Finite (rs E).range := (oEx l E fd).1
  have h4 : Finite (OE E ⧸ RingHom.ker (rs E)) := Finite.of_equiv _ (rs E).quotientKerEquivRange.symm.toEquiv
  rw [ker_residue_eq_span_uniformizer h1 h2] at h4
  have h5 := Ideal.finite_quotient_pow (I := Ideal.span {ϖ}) ⟨{ϖ}, by simp⟩ c
  rwa [Ideal.span_singleton_pow] at h5

theorem fin_res {A : Type} [CommRing A] [IsLocalRing A] [Algebra (OE E) A] [Module.Finite (OE E) A]
    (h : algebraMap (OE E) A ϖ ∈ maximalIdeal A) : Finite (ResidueField A) := by
  have := fin_quot fd h1 h2 1
  refine fin_of_kill (O := OE E) (M := A) (residue A).toAddMonoidHom residue_surjective (Ideal.span {ϖ ^ 1}) fun o ho x => ?_
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ho
  show residue A (_ • x) = 0
  rw [Algebra.smul_def, pow_one, map_mul, map_mul, map_mul, (residue_eq_zero_iff _).2 h]
  simp
omit fd h1 h2

variable {R : UnitaryCohomologyData F E q N m} (hOk : R.Ok)

theorem rr_C_eq_res_C (a : Aco E q N m) : rr hOk (C a) = R.res (C a) := by
  show R.res (incl hOk (C a)) = _
  rw [incl, aeval_C]; rfl

include hOk in
theorem res_O (o : OE E) : R.res (C (algebraMap (OE E) (Aco E q N m) o)) = rs E o := by
  have := hOk.resS (algebraMap (OE E) _ o)
  rw [AlgHom.commutes] at this
  exact this

def fA (R : UnitaryCohomologyData F E q N m) : Aco E q N m →+* kl l := R.res.comp C

include hOk in
theorem ker_eq_maximalIdeal_coeffRing [IsLocalRing (Aco E q N m)] [Module.Finite (OE E) (Aco E q N m)] : RingHom.ker (fA R) = maximalIdeal (Aco E q N m) := by
  have hc : (RingHom.ker (fA R)).comap (algebraMap (OE E) (Aco E q N m)) = maximalIdeal (OE E) := by
    ext o
    rw [Ideal.mem_comap, RingHom.mem_ker, mem_lam, ← residue_eq_zero_iff_norm_lt_one₃, ← res_O hOk o]; rfl
  have : (RingHom.ker (fA R)).IsPrime := RingHom.ker_isPrime _
  have hm : (RingHom.ker (fA R)).IsMaximal :=
    CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := OE E) _ (by rw [hc]; infer_instance)
  exact IsLocalRing.eq_maximalIdeal hm

theorem card_complexPlaces_pos₅ : 0 < Fintype.card (AutomorphicRepresentationsGL.CP F) :=
  Fintype.card_pos_iff.2 ⟨⟨Classical.arbitrary _, NumberField.IsTotallyComplex.isComplex _⟩⟩

theorem conjPlace_mem_placesOver₈ {p : ℕ} {w : Pl F} (h : w ∈ UnitaryTraceFormula.ovP F p) : cP (E := F) w ∈ UnitaryTraceFormula.ovP F p := (UnitarySimilitudeShimura.E.nat_mem_cPl w p).2 h

theorem qw_apply_cP (w : Pl F) : LocalGlobalTorsion.qw (cP (E := F) w) = LocalGlobalTorsion.qw w := by
  let c : 𝓞 F ≃+* 𝓞 F := (IsCMField.ringOfIntegersComplexConj F).toRingEquiv
  have e : w.asIdeal = (cP (E := F) w).asIdeal.map (c : 𝓞 F →+* 𝓞 F) :=
    (Ideal.map_comap_of_surjective (c : 𝓞 F →+* 𝓞 F) c.surjective w.asIdeal).symm
  exact Nat.card_congr (Ideal.quotientEquiv _ _ c e).toEquiv
end DerivedPatching.HeckePolynomialMap
end
end
section
open MvPolynomial NumberField LocalLiftingRing CharactersWithLocalConditions IsLocalRing
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.HeckePolynomialMap
open ArithmeticGroupCohomology DerivedPatching.UnitaryDoubleCosetTransport ShrunkenLevelCoefficientChange
variable {l : ℕ} [Fact l.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
  {R : UnitaryCohomologyData F E q N m}

structure Sm (R : UnitaryCohomologyData F E q N m) (J₀ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) : Prop where
  sub : SubLev R.D J₀
  lev : IsLev J₀
  le : ∀ w, J₀ w ≤ R.D.J w
  off : ∀ w ∉ R.B, J₀ w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)
  tr : ∀ k, k ∈ unitaryProductLevel₃ J₀ → ∃ h : k ∈ R.Y.L.K, R.Y.L.χ ⟨k, h⟩ = 1

theorem prod_mono {J J' : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)} (h : ∀ w, J w ≤ J' w) : unitaryProductLevel₃ J ≤ unitaryProductLevel₃ J' :=
  iInf_mono fun w => Subgroup.comap_mono (h w)

theorem exists_smallLevel (hOk : R.Ok) : ∃ J₀, Sm R J₀ := by
  obtain ⟨J', hJ', h1, h2⟩ := hOk.ker
  have hmx : ∀ w ∉ R.D.Y ∪ R.D.Z, J' w ⊓ R.D.J w = TameTaylorWilesSystems.Kx w 4 := fun w hw => by
    rw [h1 w hw, hOk.ok.mx w hw, ← maximalCompact_eq_integralGL]; exact inf_idem _
  have hop : ∀ w, IsOpen ((J' w ⊓ R.D.J w : Subgroup _) : Set (TameTaylorWilesSystems.Gv w 4)) := fun w =>
    (hJ'.1 w).1.inter (hOk.ok.op w).1
  refine ⟨fun w => J' w ⊓ R.D.J w, ⟨hOk.ok, fun w => ⟨hop w, inf_le_right.trans (hOk.ok.op w).2⟩, hmx⟩,
    ⟨fun w => ⟨hop w, inf_le_left.trans (hJ'.1 w).2⟩, (R.D.Y ∪ R.D.Z).finite_toSet.subset fun w hw => ?_⟩, fun w => inf_le_right,
    fun w hw => (hmx w (notMem_union_of_notMem_badPlaces hOk hw)).trans (maximalCompact_eq_integralGL w), fun k hk => ?_⟩
  · by_contra h
    exact hw ((hmx w h).trans (maximalCompact_eq_integralGL w))
  · have a : k ∈ R.Y.L.K := by
      rw [R.Y.hK]; exact prod_mono (fun w => inf_le_right) hk
    exact ⟨a, h2 ⟨k, a⟩ (prod_mono (fun w => inf_le_left) hk)⟩

variable {J₀ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)}

theorem mid_L (hJ : Sm R J₀) : Mid R.Y.L (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J) :=
  ⟨fun k hk => (hJ.tr k hk).1, R.Y.hK.le, fun k hk => (hJ.tr k hk).2⟩

theorem mid_th [IsLocalRing (Aco E q N m)] (M : Mid R.Y.L (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J)) :
    Mid (Lth R.Y.L) (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J) :=
  ⟨le_Lth _ M.h0 M.tr, (Lth_le _).trans M.h1, fun k hk => Units.ext ((Lth_chi _ _).trans (congrArg Units.val (M.tr k hk)))⟩

theorem prod_integralGLSubgroup (hOk : R.Ok) : unitaryProductLevel₃ R.D.J ≤ unitaryProductLevel₃ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4) :=
  prod_mono fun w => (hOk.ok.op w).2.trans (maximalCompact_eq_integralGL w).le

theorem open_of {S : Type} [CommRing S] {L' : Level S (UUa F)} (hOk : R.Ok) (hJ : Sm R J₀) (M : Mid L' (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J)) :
    OpenOff L' R.B :=
  ⟨M.h1.trans (prod_integralGLSubgroup hOk), J₀, hJ.lev, hJ.off, fun k hk => ⟨M.h0 hk, M.tr k hk⟩⟩

theorem sphericalOperator_properties (hS : LocStr) (hG : LocGlob) (hC : LocComm) (hOk : R.Ok) (hs : SubLev R.D J₀) (S : Type) [CommRing S]
    (z : Pl F → Pl F) (hzB : ∀ w, w ∉ R.B → z w ∉ R.B) (hzs : ∀ w, cP (E := F) w ≠ w → cP (E := F) (z w) ≠ z w) :
    (∀ x : SphericalVariableIndex R, dq S R.D (z x.1.1) (x.2.val + 1) ∈ heckeCentraliser (S := S) (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J)) ∧
    ∀ x y : SphericalVariableIndex R, dq S R.D (z x.1.1) (x.2.val + 1) * dq S R.D (z y.1.1) (y.2.val + 1) -
      dq S R.D (z y.1.1) (y.2.val + 1) * dq S R.D (z x.1.1) (x.2.val + 1) ∈ (Level.triv S (unitaryProductLevel₃ J₀)).ideal :=
  ⟨fun x => sphericalOperator_mem_cent hS hG hC hs (hzs _ x.1.2.2) (notMem_union_of_notMem_badPlaces hOk (hzB _ x.1.2.1)) _,
   fun x y => sphericalOperator_comm hS hG hC hs (hzs _ x.1.2.2) (notMem_union_of_notMem_badPlaces hOk (hzB _ x.1.2.1)) (hzs _ y.1.2.2) (notMem_union_of_notMem_badPlaces hOk (hzB _ y.1.2.1)) _ _⟩

theorem cP_good_of_not_mem (hOk : R.Ok) {w : Pl F} (h : w ∉ R.B) : cP (E := F) w ∉ R.B := fun h' => h (by
  have := hOk.sub.2.2 _ h'
  rwa [cP_comp_cc] at this)

theorem split_of_cP_condition {w : Pl F} (h : cP (E := F) w ≠ w) : cP (E := F) (cP (E := F) w) ≠ cP (E := F) w := by
  rw [cP_comp_cc]; exact h.symm

def oS (R : UnitaryCohomologyData F E q N m) (S : Type) [CommRing S] (x : SphericalVariableIndex R) : MonoidAlgebra S (UUa F) := dq S R.D x.1.1 (x.2.val + 1)
def conjugateSphericalOperator (R : UnitaryCohomologyData F E q N m) (S : Type) [CommRing S] (x : SphericalVariableIndex R) : MonoidAlgebra S (UUa F) := dq S R.D (cP (E := F) x.1.1) (x.2.val + 1)

theorem opS (hS : LocStr) (hG : LocGlob) (hC : LocComm) (hOk : R.Ok) (hs : SubLev R.D J₀) (S : Type) [CommRing S] :
    (∀ x, oS R S x ∈ heckeCentraliser (S := S) (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J)) ∧
    ∀ x y, oS R S x * oS R S y - oS R S y * oS R S x ∈ (Level.triv S (unitaryProductLevel₃ J₀)).ideal :=
  sphericalOperator_properties hS hG hC hOk hs S id (fun _ h => h) (fun _ h => h)

theorem opC (hS : LocStr) (hG : LocGlob) (hC : LocComm) (hOk : R.Ok) (hs : SubLev R.D J₀) (S : Type) [CommRing S] :
    (∀ x, conjugateSphericalOperator R S x ∈ heckeCentraliser (S := S) (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J)) ∧
    ∀ x y, conjugateSphericalOperator R S x * conjugateSphericalOperator R S y - conjugateSphericalOperator R S y * conjugateSphericalOperator R S x ∈ (Level.triv S (unitaryProductLevel₃ J₀)).ideal :=
  sphericalOperator_properties hS hG hC hOk hs S (fun w => cP (E := F) w) (fun _ => cP_good_of_not_mem hOk) (fun _ => split_of_cP_condition)

theorem dbl_res {S S' 𝒢 H : Type} [CommRing S] [CommRing S'] [Group 𝒢] [Group H] (f : S →+* S') (j : H →* 𝒢) (Kw : Subgroup H)
    (δ : H) (hf : (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite) :
    MonoidAlgebra.mapRingHom 𝒢 f (dbl S j Kw δ) = dbl S' j Kw δ := by
  rw [dbl, dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [MonoidAlgebra.mapRingHom_single, map_one]

end DerivedPatching.HeckePolynomialMap
end
end
section
open MvPolynomial NumberField LocalLiftingRing CharactersWithLocalConditions IsLocalRing
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.HeckePolynomialMap
open ArithmeticGroupCohomology DerivedPatching.UnitaryDoubleCosetTransport ShrunkenLevelCoefficientChange
variable {l : ℕ} [Fact l.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
  {R : UnitaryCohomologyData F E q N m} {J₀ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)}

theorem dat_ex (hA : ActMk) (hS : LocStr) (hG : LocGlob) (hC : LocComm) (hOk : R.Ok) (hJ : Sm R J₀)
    [IsLocalRing (Aco E q N m)] [Finite (ResidueField (Aco E q N m))]
    (hr0 : ∀ a ∈ maximalIdeal (Aco E q N m), rr hOk (C a) = 0) :
    ∃ (D : Dat R.Y.L (SphericalVariableIndex R) (kl l)) (a₀' : (Level.triv (Aco E q N m) (Lth R.Y.L).K).Act (SphericalPolynomialRing R)),
      D.r = rr hOk ∧ (∀ x : SphericalVariableIndex R, D.a.op (X x) = dq _ R.D x.1.1 (x.2.val + 1)) ∧
      (∀ x : SphericalVariableIndex R, D.ak.op (X x) = dq _ R.D x.1.1 (x.2.val + 1)) ∧
      D.ak.op = polyOp (oS R _) ∧ D.ak'.op = polyOp (conjugateSphericalOperator R _) ∧
      (∀ x : SphericalVariableIndex R, a₀'.op (X x) = dq _ R.D (cP (E := F) x.1.1) (x.2.val + 1)) ∧
      ∀ x : SphericalVariableIndex R, D.ak'.op (X x) - MonoidAlgebra.mapRingHom _ (residue _) (a₀'.op (X x)) ∈
        (Level.triv (ResidueField (Aco E q N m)) (Lth R.Y.L).K).ideal := by
  have M₀ := mid_L hJ
  have M₁ := mid_th M₀
  have Mt : ∀ (S : Type) [CommRing S], Mid (Level.triv S (Lth R.Y.L).K) (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J) := fun S _ => mid_triv M₁.h0 M₁.h1
  have oI := fun (S : Type) [CommRing S] => opS (J₀ := J₀) hS hG hC hOk hJ.sub S
  have oJ := fun (S : Type) [CommRing S] => opC (J₀ := J₀) hS hG hC hOk hJ.sub S
  obtain ⟨a, p1, p2⟩ := M₀.act hA (oS R (Aco E q N m)) (oI (Aco E q N m)).1 (oI (Aco E q N m)).2
  obtain ⟨a₁, q1, q2⟩ := M₁.act hA (oS R (Aco E q N m)) (oI (Aco E q N m)).1 (oI (Aco E q N m)).2
  obtain ⟨a₀, r1, r2⟩ := (Mt (Aco E q N m)).act hA (oS R (Aco E q N m)) (oI (Aco E q N m)).1 (oI (Aco E q N m)).2
  obtain ⟨a₀', s1, s2⟩ := (Mt (Aco E q N m)).act hA (conjugateSphericalOperator R (Aco E q N m)) (oJ (Aco E q N m)).1 (oJ (Aco E q N m)).2
  obtain ⟨ak, t1, t2⟩ := (Mt (ResidueField (Aco E q N m))).act hA (oS R (ResidueField (Aco E q N m))) (oI (ResidueField (Aco E q N m))).1 (oI (ResidueField (Aco E q N m))).2
  obtain ⟨ak', u1, u2⟩ := (Mt (ResidueField (Aco E q N m))).act hA (conjugateSphericalOperator R (ResidueField (Aco E q N m))) (oJ (ResidueField (Aco E q N m))).1 (oJ (ResidueField (Aco E q N m))).2
  obtain ⟨rk, hrk⟩ := rk_ex (rr hOk) hr0
  have dres : ∀ (w : Pl F) (i : ℕ), w ∉ R.B → cP (E := F) w ≠ w →
      MonoidAlgebra.mapRingHom _ (residue _) (dq (Aco E q N m) R.D w i) = dq (ResidueField (Aco E q N m)) R.D w i := fun w i h1 h2 =>
    dbl_res _ _ _ _ (sphericalOperator_sub_hk_mem_ideal (S := Aco E q N m) hS hG hC hJ.sub h2 (notMem_union_of_notMem_badPlaces hOk h1) i).1
  refine ⟨⟨a, a₁, a₀, ak, ak', rr hOk, rk, fun t => by rw [p1, q1], fun t => by rw [q1, r1], fun t k => ?_, fun t k => ?_, fun x => ?_, hrk, ?_⟩,
    a₀', rfl, p2, t2, t1, u1, s2, fun x => ?_⟩
  · rw [r1]; exact (Mt (Aco E q N m)).comm _ (oI (Aco E q N m)).1 t (M₁.h1 k.2)
  · rw [q1]; exact M₁.comm _ (oI (Aco E q N m)).1 t (M₀.h1 k.2)
  · rw [t2, r2]
    show dq _ R.D x.1.1 (x.2.val + 1) - MonoidAlgebra.mapRingHom _ (residue _) (dq _ R.D x.1.1 (x.2.val + 1)) ∈ _
    rw [dres _ _ x.1.2.1 x.1.2.2, sub_self]; exact zero_mem _
  · rw [Lth_sub]; infer_instance
  · rw [u2, s2]
    show dq _ R.D (cP (E := F) x.1.1) (x.2.val + 1) - MonoidAlgebra.mapRingHom _ (residue _) (dq _ R.D (cP (E := F) x.1.1) (x.2.val + 1)) ∈ _
    rw [dres _ _ (cP_good_of_not_mem hOk x.1.2.1) (split_of_cP_condition x.1.2.2), sub_self]; exact zero_mem _

theorem strat {k : Type} [Field k] [Finite k] [CharP k l] {K₁ : Subgroup (UUa F)} (hStr : KlingenBorelStrataDie) (hS : LocStr) (hG : LocGlob)
    (hC : LocComm) (hOk : R.Ok) (hJ : Sm R J₀) (M : Mid (Level.triv k K₁) (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J))
    (ak : (Level.triv k K₁).Act (MvPolynomial (SphericalVariableIndex R) k)) (hak : ∀ x : SphericalVariableIndex R, ak.op (X x) = dq k R.D x.1.1 (x.2.val + 1))
    (rk : MvPolynomial (SphericalVariableIndex R) k →+* kl l) (hrk : ∀ x, rk (X x) = rr hOk (X x)) (Q : Subgroup (UUq F))
    (hQ : Q ∈ ({klingen F, borelU F} : Set (Subgroup (UUq F)))) (n : ℕ) :
    LocalisationVanishes (RingHom.ker rk) (groupCohomology (Rep.res Q.subtype (coef ak k (unitaryRationalToAdelic F))) n) := by
  obtain ⟨w₀, hw₀, hs₀, -⟩ := hOk.auxiliaryCondition₂ ⊤ ∅ (by simp)
  have hB₀ : w₀ ∉ R.B := fun h => hw₀ (Finset.mem_union_left _ h)
  let x₀ : SphericalVariableIndex R := (⟨w₀, hB₀, hs₀⟩, 0)
  let y : Pl F → ℕ → SphericalVariableIndex R := fun w i => Sum.elim id (fun _ => x₀) (yy R w i)
  have ey : ∀ (w : Pl F) (h : w ∉ R.B ∧ cP (E := F) w ≠ w) (i : ℕ), y w i = (⟨w, h⟩, ⟨(i - 1) % 4, Nat.mod_lt _ (by norm_num)⟩) ∧
      yy R w i = .inl (y w i) := fun w h i => by
    have e0 : yy R w i = .inl (⟨w, h⟩, ⟨(i - 1) % 4, Nat.mod_lt _ (by norm_num)⟩) := dif_pos h
    simp only [y, e0, Sum.elim_inl, id, and_self]
  have hv : SphVar ak R.B (jS R.D) R.D.ϖ y := fun w hw hsp => by
    refine ⟨by rw [jS_of_cP hsp]; exact hOk.ok.loc w hsp, hOk.ok.unif w, fun i i1 i4 => ?_⟩
    rw [(ey w ⟨hw, hsp⟩ i).1, hak]
    show dq k R.D w ((i - 1) % 4 + 1) - _ ∈ _
    rw [show (i - 1) % 4 + 1 = i by omega]
    exact M.dq hS hG hC hJ.sub hsp (notMem_union_of_notMem_badPlaces hOk hw) i
  have hn : PlaceCarriesOperator R.B R.D.ϖ y rk := fun U Z hU => by
    obtain ⟨w, hw, hsp, h1, h2, h3⟩ := hOk.auxiliaryCondition₂ U Z hU
    have hB : w ∉ R.B := fun h => hw (Finset.mem_union_left _ h)
    refine ⟨w, hw, hsp, h1, h2, ?_⟩
    have e : systemSequenceOfVariables (y w) rk = systemSequenceOfVariables (yy R w) ((rr hOk).comp (th R).toRingHom) := by
      funext i
      unfold systemSequenceOfVariables
      split_ifs
      · rw [(ey w ⟨hB, hsp⟩ i).2, hrk]
        show _ = rr hOk (th R (X _))
        rw [th, aeval_X, Sum.elim_inl]
      · rfl
    rw [e, heckePolynomial_spherical_eq_map_res hOk hB rfl]
    exact h3
  exact hStr l F k K₁ R.B (SphericalVariableIndex R) ak (jS R.D) R.D.ϖ y rk (open_of hOk hJ M) hv hn Q hQ n

theorem transp {k : Type} [Field k] {K₁ : Subgroup (UUa F)} (hTr : TranspU) (hS : LocStr) (hOk : R.Ok) (hJ : Sm R J₀)
    (M : Mid (Level.triv k K₁) (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J)) (a a' : (Level.triv k K₁).Act (MvPolynomial (SphericalVariableIndex R) k))
    (h1 : a.op = polyOp (oS R k)) (h2 : a'.op = polyOp (conjugateSphericalOperator R k)) : Transp a a' := by
  have H := hy_shp_of_locStr_of_subLev (S := k) hS hJ.sub
  have mem : ∀ w ∉ R.B, ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4), jS R.D w x ∈ K₁ := fun w hw x hx => by
    by_cases hsp : cP (E := F) w ≠ w
    · obtain ⟨τ, ht⟩ := exists_conjugatePlaceDuality hS w
      refine M.h0 ((j_mem H hsp (show w ∉ (shp R.D J₀).Z from notMem_union_of_notMem_badPlaces hOk hw) ht x).2 ?_)
      show x ∈ J₀ w
      rwa [hJ.off w hw]
    · have : jS R.D w = 1 := if_neg hsp
      rw [this]; exact K₁.one_mem
  refine hTr F k K₁ R.B (jS R.D) R.D.ϖ a a' (M.h1.trans (prod_integralGLSubgroup hOk)) mem (fun g hg w hw => K₁.mul_mem hg (K₁.inv_mem
    (mem w hw _ ?_))) (fun w hw => by rw [jS_of_cP hw]; exact hOk.ok.loc w hw) hOk.ok.unif h1 h2
  have := (mem_prod (D := R.D)).1 (M.h1 hg) w
  rw [hOk.ok.mx w (notMem_union_of_notMem_badPlaces hOk hw)] at this
  rwa [← maximalCompact_eq_integralGL]
end DerivedPatching.HeckePolynomialMap
end
end
section
open MvPolynomial NumberField LocalLiftingRing CharactersWithLocalConditions IsLocalRing
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.HeckePolynomialMap
open ArithmeticGroupCohomology DerivedPatching.UnitaryDoubleCosetTransport ShrunkenLevelCoefficientChange
variable {l : ℕ} [Fact l.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
  {R : UnitaryCohomologyData F E q N m} {J₀ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)}

theorem not_sq {w : Pl F} (h : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) : (l : 𝓞 F) ∉ w.asIdeal ^ 2 := fun hm => by
  have e : Valued.v (algebraMap F (Fv w) (((l : 𝓞 F)) : F)) = w.intValuation (l : 𝓞 F) :=
    (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _).trans (w.valuation_of_algebraMap _)
  rw [show algebraMap F (Fv w) (((l : 𝓞 F)) : F) = (l : Fv w) by simp, h] at e
  have h2 := (w.intValuation_le_pow_iff_mem (l : 𝓞 F) 2).2 hm
  rw [← e, WithZero.exp_le_exp] at h2
  omega

theorem char_res [IsLocalRing (Aco E q N m)] (hl : (l : Aco E q N m) ∈ maximalIdeal (Aco E q N m)) :
    CharP (ResidueField (Aco E q N m)) l := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 ?_
  have := (residue_eq_zero_iff _).2 hl
  rwa [map_natCast] at this

structure DiagramChaseHypotheses₂ : Prop where
  abs : IntegralDiagramChase
  sF : SteinF
  sD : SteinbergDevissage
  tB : TopBd
  tS : TopSt
  tF : TopFin
  lD : LevDesc
  dC : CharacterDevissage
  sh : ShapiroLemma₃
  str : KlingenBorelStrataDie
  tr : TranspU
  act : ActMk
  ls : LocStr
  lg : LocGlob
  lc : LocComm
  geo : ConnectedGeometryUnitary
  neat : NeatLevelUnitary
  spl : LargePrimeSplits

set_option maxHeartbeats 1600000 in
theorem s6_run (H : DiagramChaseHypotheses₂) (hLow : LowAt l F E) (hUn : UnitaryLift.Unr F) (fd : FiniteDimensional ℚ_[l] E) (hOk : R.Ok) {Cc : ℕ} (hl2 : 2 < l)
    (hLg : PolarisedDeformation.Lrg Cc l F) (fl : FinLocA E (Aco E q N m)) (Nd : Ideal (Aco E q N m)) :
    ∃ (a : R.Y.L.Act (SphericalPolynomialRing R)) (ϖ : OE E) (X : Geom (unitaryRationalToAdelic F) R.Y.L.K (8 * Fintype.card (AutomorphicRepresentationsGL.CP F))),
      (ϖ : Ql l) ≠ 0 ∧ ‖(ϖ : Ql l)‖ < 1 ∧ (∀ x : SphericalVariableIndex R, a.op (MvPolynomial.X x) = dq _ R.D x.1.1 (x.2.val + 1)) ∧ Orb X.Pln (siegel F) ∧
      Module.Finite (OE E) (RestrictScalars (OE E) (SphericalPolynomialRing R) (coh a Nd (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)))) ∧
      (∃ t ∉ RingHom.ker (rr hOk), ∀ x : coh a Nd (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)),
        (∃ c : ℕ, (algebraMap (OE E) (SphericalPolynomialRing R) ϖ ^ c) • x = 0) → t • x = 0) ∧
      ∀ c : ℕ, ∃ t ∉ RingHom.ker (rr hOk), ∀ x : groupCohomology (funRep X.Pln (coef a Nd (unitaryRationalToAdelic F))) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)),
        (algebraMap (OE E) (SphericalPolynomialRing R) ϖ ^ c) • x = 0 → t • x ∈ LinearMap.range (toStr X.Pln (coef a Nd (unitaryRationalToAdelic F)) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) := by
  have := fl.1
  have := fl.2.1
  have := fl.2.2
  have := noethO fd
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  obtain ⟨J₀, hJ⟩ := exists_smallLevel hOk
  have hker := ker_eq_maximalIdeal_coeffRing hOk
  have hϖm : algebraMap (OE E) (Aco E q N m) ϖ ∈ maximalIdeal (Aco E q N m) := by
    rw [← hker]; exact (res_O hOk ϖ).trans (residue_eq_zero_iff_norm_lt_one₃.2 h1)
  have hlm : (l : Aco E q N m) ∈ maximalIdeal (Aco E q N m) := by
    rw [← hker, ← map_natCast (algebraMap (OE E) (Aco E q N m)) l]
    exact (res_O hOk _).trans (residue_eq_zero_iff_norm_lt_one₃.2 norm_natCast_coefficientRing_lt_one)
  have fk := fin_res fd h1 h2 hϖm
  have ck := char_res hlm
  have hr0 : ∀ a ∈ maximalIdeal (Aco E q N m), rr hOk (C a) = 0 := fun a ha => by
    rw [rr_C_eq_res_C]; rw [← hker] at ha; exact ha
  obtain ⟨D, a₀', e, d1, d2, d3, d4, d5, d6⟩ := dat_ex H.act H.ls H.lg H.lc hOk hJ hr0
  have M₀ := mid_L hJ
  have M₁ := mid_th M₀
  have Mt : ∀ (S : Type) [CommRing S], Mid (Level.triv S (Lth R.Y.L).K) (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J) := fun S _ => mid_triv M₁.h0 M₁.h1
  obtain ⟨X, oP, oL, oF, hCn⟩ := H.geo F R.Y.L.K hUn ⟨M₀.h1.trans (prod_integralGLSubgroup hOk), J₀, hJ.lev, M₀.h0⟩
    (H.neat F _ R.w₀ l Fact.out (by omega) hOk.fs.2.2 (not_sq (H.spl Cc l F Fact.out hLg _ hOk.fs.2.2).1.2.2) fun k hk i j =>
      hOk.neat _ ((mem_prod (D := R.D)).1 (M₀.h1 hk) _) i j)
  have dp := card_complexPlaces_pos₅ (F := F)
  have hrk : ∀ x, D.rk (MvPolynomial.X x) = rr hOk (MvPolynomial.X x) := fun x => by
    rw [← e, D.hr, MvPolynomial.map_X]
  have dF : ∀ j, LocalisationVanishes (RingHom.ker D.rk) (groupCohomology (Rep.res (borelU F).subtype (coef D.ak (ResidueField (Aco E q N m)) (unitaryRationalToAdelic F))) j) := fun j =>
    strat H.str H.ls H.lg H.lc hOk hJ (Mt _) D.ak d2 D.rk hrk _ (by simp) j
  have dL : ∀ j, LocalisationVanishes (RingHom.ker D.rk) (groupCohomology (Rep.res (klingen F).subtype (coef D.ak (ResidueField (Aco E q N m)) (unitaryRationalToAdelic F))) j) := fun j =>
    strat H.str H.ls H.lg H.lc hOk hJ (Mt _) D.ak d2 D.rk hrk _ (by simp) j
  have hTr := transp H.tr H.ls hOk hJ (Mt _) D.ak D.ak' d3 d4
  have hrkc : rr hOk = D.rk.comp (MvPolynomial.map (residue _)) := RingHom.ext fun t => by rw [← e]; exact D.hr t
  have hrO : ∀ o : OE E, rr hOk (C (algebraMap _ _ o)) = rs E o := fun o => by rw [rr_C_eq_res_C]; exact res_O hOk o
  have lowC := low H.act H.ls H.lg H.lc hOk hJ.sub hLow _ (Mt _) (open_of hOk hJ (Mt _)) fl hrO a₀' (fun w => cP (E := F) w) cP_comp_cc
    (fun _ => cP_good_of_not_mem hOk) (fun _ => split_of_cP_condition) (fun _ _ => conjPlace_mem_placesOver₈) qw_apply_cP d5 (ResidueField (Aco E q N m)) inferInstance inferInstance
    (4 * Fintype.card (AutomorphicRepresentationsGL.CP F) - 1) (by omega)
  have hD' : LocalisationVanishes (RingHom.ker D.rk) (coh D.ak' (ResidueField (Aco E q N m)) (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F) - 1)) := by
    obtain ⟨β, -, hβ⟩ := semi_eqv (coef a₀' (ResidueField (Aco E q N m)) (unitaryRationalToAdelic F)) (coef D.ak' (ResidueField (Aco E q N m)) (unitaryRationalToAdelic F)) (fnE _ a₀' D.ak') (fun _ _ => rfl)
      (4 * Fintype.card (AutomorphicRepresentationsGL.CP F) - 1)
    refine dies_ker_of_semilinear_equiv₂ D.rk _ β (fun t x => hβ t _ (fun f => fnE_smul_eq_map_residue_smul a₀' D.ak' d6 t f) x) ?_
    rw [← hrkc]; exact lowC
  have hQ : ∀ c, Finite (QuotientByPowerSMul Nd (algebraMap (OE E) (Aco E q N m) ϖ) c) := fun c => by
    have := fin_quot fd h1 h2 c
    exact finite_quotient_of_finite_mod_pow Nd ϖ c
  have hDL : LocalisationVanishes (RingHom.ker D.r) (coh D.a (QuotientByPowerSMul Nd (algebraMap (OE E) (Aco E q N m) ϖ) 1) (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F) - 1)) := by
    have := hQ 1
    rw [e]
    exact low H.act H.ls H.lg H.lc hOk hJ.sub hLow _ M₀ (open_of hOk hJ M₀) fl hrO D.a id (fun _ => rfl) (fun _ h => h) (fun _ h => h)
      (fun _ _ h => h) (fun _ => rfl) d1 _ inferInstance inferInstance _ (by omega)
  have hϖ : algebraMap (OE E) (SphericalPolynomialRing R) ϖ ∈ RingHom.ker D.r := by
    rw [e, RingHom.mem_ker, MvPolynomial.algebraMap_apply]
    exact hr0 _ hϖm
  have hnz : ∀ x : (Aco E q N m), algebraMap (OE E) (Aco E q N m) ϖ * x = 0 → x = 0 := fun x hx => by
    rw [← Algebra.smul_def] at hx
    exact (smul_eq_zero.1 hx).resolve_left fun h => h0 (by rw [h]; rfl)
  have core := D.core (unitaryRationalToAdelic F) X H.abs H.sF H.sD H.tB H.tS H.tF H.lD H.dC H.sh hCn (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))
    (4 * Fintype.card (AutomorphicRepresentationsGL.CP F) - 1) (by omega) (by omega) rfl ϖ Nd hϖ fl.2.1 hnz (complO fd h0 h1) hQ (borelU F) (klingen F) oF oL dF dL hTr hD' hDL
  rw [e] at core
  exact ⟨D.a, ϖ, X, h0, h1, d1, oP, core⟩
end DerivedPatching.HeckePolynomialMap
end
end
section
open MvPolynomial NumberField LocalLiftingRing CharactersWithLocalConditions IsLocalRing CategoryTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.HeckePolynomialMap
open ArithmeticGroupCohomology DerivedPatching.UnitaryDoubleCosetTransport ShrunkenLevelCoefficientChange
variable {l : ℕ} [Fact l.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
  {R : UnitaryCohomologyData F E q N m}

theorem semi_res {T T' Γ : Type} [CommRing T] [CommRing T'] [Group Γ] (M : Rep T Γ) (M' : Rep T' Γ) (b : M.V →+ M'.V) (P : Subgroup Γ) (n : ℕ)
    (β : groupCohomology M n →+ groupCohomology M' n)
    (βP : groupCohomology (Rep.res P.subtype M) n →+ groupCohomology (Rep.res P.subtype M') n)
    (h1 : Induces (MonoidHom.id Γ) M M' b n β) (h2 : Induces (MonoidHom.id P) (Rep.res P.subtype M) (Rep.res P.subtype M') b n βP)
    (c : groupCohomology M n) :
    βP ((groupCohomology.map P.subtype (𝟙 _) n).hom c) = (groupCohomology.map P.subtype (𝟙 _) n).hom (β c) := by
  obtain ⟨z, rfl⟩ := CupProductInjectivity₂.pi_surj M n c
  obtain ⟨z', a1, e1⟩ := h1 z
  rw [e1, groupCohomology.π_map_apply, groupCohomology.π_map_apply]
  obtain ⟨w', a2, e2⟩ := h2 (groupCohomology.cocyclesMap P.subtype (𝟙 _) n z)
  rw [e2]
  congr 1
  refine PolynomialOperatorMap₂.i_inj _ n (funext fun γ => ?_)
  rw [a2 γ]
  have p1 := congrFun (CocyclesAsFunctions.map_pi P.subtype (𝟙 (Rep.res P.subtype M)) n z) γ
  have p2 := congrFun (CocyclesAsFunctions.map_pi P.subtype (𝟙 (Rep.res P.subtype M')) n z') γ
  exact ((congrArg b p1).trans (a1 _).symm).trans p2.symm

theorem dvd_pow' {ϖ o : OE E} (h1 : ‖(ϖ : Ql l)‖ < 1) (ho : o ≠ 0) : ∃ c : ℕ, o ∣ ϖ ^ c := by
  have h0 : (o : Ql l) ≠ 0 := fun h => ho (Subtype.ext h)
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) h1
  refine ⟨c, dvd_of_norm h0 ?_⟩
  simpa using hc.le

theorem incl_O (hOk : R.Ok) (o : OE E) : incl hOk (algebraMap (OE E) (SphericalPolynomialRing R) o) = algebraMap (OE E) R.T o := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, incl, aeval_C]; rfl

theorem act_cmp (hA : ActMk) (hS : LocStr) (hG : LocGlob) (hC : LocComm) (hOk : R.Ok) {J₀ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)} (hJ : Sm R J₀)
    (a : R.Y.L.Act (SphericalPolynomialRing R)) (ha : ∀ x : SphericalVariableIndex R, a.op (X x) = dq _ R.D x.1.1 (x.2.val + 1)) (t : SphericalPolynomialRing R) :
    a.op t - R.Y.a.op (incl hOk t) ∈ R.Y.L.ideal := by
  refine (hA _ _ _ R.Y.L).2.1 a (actCompAlgHom R.Y.a (incl hOk)) (fun x => ?_) t
  show a.op (X x) - R.Y.a.op (incl hOk (X x)) ∈ _
  have hY := notMem_union_of_notMem_badPlaces hOk x.1.2.1
  have h1 := (mid_L hJ).dq hS hG hC hJ.sub x.1.2.2 hY (x.2.val + 1)
  have h2 := R.Y.hop ⟨_, mem_I hOk x⟩
  rw [jS_of_cP x.1.2.2] at h1
  rw [ha, incl, aeval_X]
  have h3 := sub_mem h1 (by
    have : _ := h2
    rw [hOk.ok.mx _ hY] at this
    exact this)
  rwa [sub_sub_sub_cancel_right] at h3

theorem tr_all {O T T' Γ K' : Type} [CommRing O] [CommRing T] [CommRing T'] [CommRing K'] [Algebra O T] [Algebra O T'] [Group Γ]
    (hSh : ShapiroLemma₃) (M : Rep T Γ) (M' : Rep T' Γ) (b : M.V ≃+ M'.V) (hb : ∀ γ x, b (M.ρ γ x) = M'.ρ γ (b x)) (φ : T →+* T')
    (hφ : ∀ o, φ (algebraMap O T o) = algebraMap O T' o) (hsm : ∀ t x, b (t • x) = φ t • b x) (P : Subgroup Γ) (Y : Type)
    [MulAction Γ Y] (oP : Orb Y P) (ϖ : O) (n : ℕ) (r' : T' →+* K') (hd : ∀ o : O, o ≠ 0 → ∃ c : ℕ, o ∣ ϖ ^ c)
    (f1 : Module.Finite O (RestrictScalars O T (groupCohomology M n)))
    (f2 : ∃ t ∉ RingHom.ker (r'.comp φ), ∀ x : groupCohomology M n, (∃ c : ℕ, (algebraMap O T ϖ ^ c) • x = 0) → t • x = 0)
    (f3 : ∀ c : ℕ, ∃ t ∉ RingHom.ker (r'.comp φ), ∀ x : groupCohomology (funRep Y M) n,
      (algebraMap O T ϖ ^ c) • x = 0 → t • x ∈ LinearMap.range (toStr Y M n)) :
    Module.Finite O (RestrictScalars O T' (groupCohomology M' n)) ∧
    (∃ t ∉ RingHom.ker r', ∀ x : groupCohomology M' n, (∃ o : O, o ≠ 0 ∧ algebraMap O T' o • x = 0) → t • x = 0) ∧
    ∀ o : O, o ≠ 0 → ∃ t ∉ RingHom.ker r', ∀ x : groupCohomology (Rep.res P.subtype M') n,
      algebraMap O T' o • x = 0 → t • x ∈ LinearMap.range (groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype M')) n).hom := by
  obtain ⟨β, hI, hβ⟩ := semi_eqv M M' b hb n
  obtain ⟨βP, hIP, hβP⟩ := semi_eqv (Rep.res P.subtype M) (Rep.res P.subtype M') b (fun γ x => hb γ.1 x) n
  have hb' : ∀ t x, β (t • x) = φ t • β x := fun t x => hβ t _ (hsm t) x
  have hbP : ∀ t x, βP (t • x) = φ t • βP x := fun t x => hβP t _ (hsm t) x
  refine ⟨?_, ?_, fun o ho => ?_⟩
  · let e : RestrictScalars O T (groupCohomology M n) ≃ₗ[O] RestrictScalars O T' (groupCohomology M' n) :=
      { toFun := β, invFun := β.symm, map_add' := map_add β, left_inv := β.left_inv, right_inv := β.right_inv
        map_smul' := fun o x => (hb' (algebraMap O T o) x).trans (by rw [hφ]; rfl) }
    exact Module.Finite.equiv e
  · obtain ⟨t, ht, hk⟩ := f2
    refine ⟨φ t, ht, ?_⟩
    rintro x ⟨o, ho, hx⟩
    obtain ⟨y, rfl⟩ := β.surjective x
    obtain ⟨c, u, hu⟩ := hd o ho
    rw [← hb', hk y ⟨c, β.injective ?_⟩, map_zero]
    rw [hb', map_zero, map_pow, hφ, ← map_pow, hu, map_mul, mul_comm, mul_smul, hx, smul_zero]
  · obtain ⟨c', u, hu⟩ := hd o ho
    obtain ⟨t₀, ht₀, hk₀⟩ := f3 c'
    refine ⟨φ t₀, ht₀, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := βP.surjective x
    obtain ⟨x₀, o1, o2⟩ := oP
    obtain ⟨e, he⟩ := hSh _ _ Y x₀ P M o1 o2 n
    obtain ⟨z, rfl⟩ := e.surjective y
    have hz : (algebraMap O T ϖ ^ c') • z = 0 := e.injective (βP.injective (by
      rw [map_smul, hbP, map_zero, map_zero, map_pow, hφ, ← map_pow, hu, map_mul, mul_comm, mul_smul, hx, smul_zero]))
    obtain ⟨c₀, hc₀⟩ := hk₀ z hz
    refine ⟨β c₀, ?_⟩
    rw [← hbP, ← map_smul, ← hc₀, he]
    exact (semi_res M M' b.toAddMonoidHom P n β.toAddMonoidHom βP.toAddMonoidHom hI hIP c₀).symm

set_option maxHeartbeats 1600000 in
theorem transfer (hSh : ShapiroLemma₃) (hOk : R.Ok) (a : R.Y.L.Act (SphericalPolynomialRing R)) (ϖ : OE E) (n₁ : ℕ) (X : Geom (unitaryRationalToAdelic F) R.Y.L.K n₁) (h1 : ‖(ϖ : Ql l)‖ < 1)
    (hcmp : ∀ t, a.op t - R.Y.a.op (incl hOk t) ∈ R.Y.L.ideal) (oP : Orb X.Pln (siegel F)) (Nd : Ideal (Aco E q N m)) (n : ℕ)
    (f1 : Module.Finite (OE E) (RestrictScalars (OE E) (SphericalPolynomialRing R) (coh a Nd (unitaryRationalToAdelic F) n)))
    (f2 : ∃ t ∉ RingHom.ker (rr hOk), ∀ x : coh a Nd (unitaryRationalToAdelic F) n, (∃ c : ℕ, (algebraMap (OE E) (SphericalPolynomialRing R) ϖ ^ c) • x = 0) → t • x = 0)
    (f3 : ∀ c : ℕ, ∃ t ∉ RingHom.ker (rr hOk), ∀ x : groupCohomology (funRep X.Pln (coef a Nd (unitaryRationalToAdelic F))) n,
      (algebraMap (OE E) (SphericalPolynomialRing R) ϖ ^ c) • x = 0 → t • x ∈ LinearMap.range (toStr X.Pln (coef a Nd (unitaryRationalToAdelic F)) n)) :
    Module.Finite (OE E) (RestrictScalars (OE E) R.T (coh R.Y.a Nd (unitaryRationalToAdelic F) n)) ∧
    (∃ t ∉ RingHom.ker R.res, ∀ x : coh R.Y.a Nd (unitaryRationalToAdelic F) n,
      (∃ o : OE E, o ≠ 0 ∧ algebraMap (OE E) R.T o • x = 0) → t • x = 0) ∧
    ∀ c : ℕ, ∃ t ∉ RingHom.ker R.res, ∀ x : coh R.Y.a Nd ((unitaryRationalToAdelic F).comp (siegel F).subtype) n,
      ((l : R.T) ^ c) • x = 0 → t • x ∈ LinearMap.range (resSiegel R.Y.a Nd n).hom := by
  obtain ⟨g1, g2, g3⟩ := tr_all hSh (coef a Nd (unitaryRationalToAdelic F)) (coef R.Y.a Nd (unitaryRationalToAdelic F)) (AddEquiv.refl (R.Y.L.sub Nd)) (fun _ _ => rfl)
    (incl hOk).toRingHom (incl_O hOk) (fun t f => Subtype.ext (Level.Act.congr Nd (hcmp t) f.2)) (siegel F) X.Pln oP ϖ n R.res
    (fun o ho => dvd_pow' h1 ho) f1 f2 f3
  refine ⟨g1, g2, fun c => ?_⟩
  have hl0 : ((l : OE E) ^ c) ≠ 0 := pow_ne_zero _ (fun h => l_ne (l := l) (by
    have := congrArg (fun x : OE E => (x : Ql l)) h
    simpa using this))
  obtain ⟨t, ht, hk⟩ := g3 _ hl0
  refine ⟨t, ht, fun x hx => hk x ?_⟩
  rw [map_pow, map_natCast]
  exact hx
end DerivedPatching.HeckePolynomialMap

open DerivedPatching.HeckePolynomialMap in
set_option maxHeartbeats 1600000 in
theorem ArithmeticGroupCohomology.s6int_of (hDL : ArithmeticGroupCohomology.DiesFiniteLengthLevel) (hAbs : ArithmeticGroupCohomology.IntegralDiagramChase) (hSF : ArithmeticGroupCohomology.SteinF) (hSD : ArithmeticGroupCohomology.SteinbergDevissage) (hStr : ArithmeticGroupCohomology.KlingenBorelStrataDie) (hTr : ArithmeticGroupCohomology.TranspU)
    (hTB : ArithmeticGroupCohomology.TopBd) (hTS : ArithmeticGroupCohomology.TopSt) (hGeo : ArithmeticGroupCohomology.ConnectedGeometryUnitary) (hSh : ArithmeticGroupCohomology.ShapiroLemma₃) (hN : ArithmeticGroupCohomology.NeatLevelUnitary) (hTF : ArithmeticGroupCohomology.TopFin) (hLD : ArithmeticGroupCohomology.LevDesc)
    (hDC : ArithmeticGroupCohomology.CharacterDevissage) (hA : ArithmeticGroupCohomology.ActMk) (hLS : ArithmeticGroupCohomology.LocStr) (hLG : ArithmeticGroupCohomology.LocGlob) (hLC : ArithmeticGroupCohomology.LocComm) (hSp : ArithmeticGroupCohomology.LargePrimeSplits) (hAco : LocallySymmetricDeRham.CoeffRingLocalFreeReduced) : ArithmeticGroupCohomology.FlatCoefficientCohomologyFiniteness := by
  obtain ⟨C₀, hC₀⟩ := hDL
  refine ⟨max C₀ 2, fun l _ F _ _ E q N m R Λ _ _ bs us un lg fd hOk _ _ => ?_⟩
  have hLg : PolarisedDeformation.Lrg C₀ l F := ⟨lt_of_le_of_lt (le_max_left _ _) lg.1, lg.2⟩
  have hl2 : 2 < l := lt_of_le_of_lt (le_max_right _ _) lg.1
  have hLow : LowAt l F E := fun A I _ _ L a V j ϖ y r Nm _ _ h1 h2 h3 h4 h5 h6 h7 =>
    hC₀ l F E A I L a V j ϖ y r Nm bs us un hLg fd h1 h2 h3 h4 h5 h6 h7
  have H : DiagramChaseHypotheses₂ := ⟨hAbs, hSF, hSD, hTB, hTS, hTF, hLD, hDC, hSh, hStr, hTr, hA, hLS, hLG, hLC, hGeo, hN, hSp⟩
  obtain ⟨a, ϖ, X, -, h1, d1, oP, f1, f2, f3⟩ := s6_run H hLow un fd hOk hl2 hLg (hAco l E q N m fd hOk.pos).1
    (RingHom.ker (algebraMap (ArithmeticGroupCohomology.Aco E q N m) Λ))
  obtain ⟨J₀, hJ⟩ := exists_smallLevel hOk
  exact transfer hSh hOk a ϖ _ X h1 (act_cmp hA hLS hLG hLC hOk hJ a d1) oP _ _ f1 f2 f3
end
end
section
open MvPolynomial NumberField LocalLiftingRing CharactersWithLocalConditions IsLocalRing CategoryTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.StratumTorsionChase
open ArithmeticGroupCohomology DerivedPatching.UnitaryDoubleCosetTransport ShrunkenLevelCoefficientChange DerivedPatching.HeckePolynomialMap
variable {l : ℕ} [Fact l.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
  {R : UnitaryCohomologyData F E q N m} {J₀ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)}

structure DiagramChaseHypotheses : Prop where
  abs : IntegralDiagramChase
  sF : SteinF
  sD : SteinbergDevissage
  tB : TopBd
  tS : TopSt
  tF : TopFin
  lD : LevDesc
  dC : CharacterDevissage
  sh : ShapiroLemma₃
  str : KlingenBorelStrataDie
  tr : TranspU
  act : ActMk
  ls : LocStr
  lg : LocGlob
  lc : LocComm
  geo : ConnectedGeometryUnitary
  neat : NeatLevelUnitary

set_option maxHeartbeats 1600000 in
theorem torsion_smul_mem_range_toStratum (H : DiagramChaseHypotheses) (hLow : LowAt l F E) (hUn : UnitaryLift.Unr F) (fd : FiniteDimensional ℚ_[l] E) (hOk : R.Ok) (hl2 : 2 < l)
    (hUnr : UnramIn l F) (fl : FinLocA E (Aco E q N m)) (Nd : Ideal (Aco E q N m)) :
    ∃ (a : R.Y.L.Act (SphericalPolynomialRing R)) (ϖ : OE E) (X : Geom (unitaryRationalToAdelic F) R.Y.L.K (8 * Fintype.card (AutomorphicRepresentationsGL.CP F))),
      (ϖ : Ql l) ≠ 0 ∧ ‖(ϖ : Ql l)‖ < 1 ∧ (∀ x : SphericalVariableIndex R, a.op (MvPolynomial.X x) = dq _ R.D x.1.1 (x.2.val + 1)) ∧ Orb X.Pln (siegel F) ∧
      Module.Finite (OE E) (RestrictScalars (OE E) (SphericalPolynomialRing R) (coh a Nd (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)))) ∧
      (∃ t ∉ RingHom.ker (rr hOk), ∀ x : coh a Nd (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)),
        (∃ c : ℕ, (algebraMap (OE E) (SphericalPolynomialRing R) ϖ ^ c) • x = 0) → t • x = 0) ∧
      ∀ c : ℕ, ∃ t ∉ RingHom.ker (rr hOk), ∀ x : groupCohomology (funRep X.Pln (coef a Nd (unitaryRationalToAdelic F))) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)),
        (algebraMap (OE E) (SphericalPolynomialRing R) ϖ ^ c) • x = 0 → t • x ∈ LinearMap.range (toStr X.Pln (coef a Nd (unitaryRationalToAdelic F)) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))) := by
  have := fl.1
  have := fl.2.1
  have := fl.2.2
  have := noethO fd
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  obtain ⟨J₀, hJ⟩ := exists_smallLevel hOk
  have hker := ker_eq_maximalIdeal_coeffRing hOk
  have hϖm : algebraMap (OE E) (Aco E q N m) ϖ ∈ maximalIdeal (Aco E q N m) := by
    rw [← hker]; exact (res_O hOk ϖ).trans (residue_eq_zero_iff_norm_lt_one₃.2 h1)
  have hlm : (l : Aco E q N m) ∈ maximalIdeal (Aco E q N m) := by
    rw [← hker, ← map_natCast (algebraMap (OE E) (Aco E q N m)) l]
    exact (res_O hOk _).trans (residue_eq_zero_iff_norm_lt_one₃.2 norm_natCast_coefficientRing_lt_one)
  have fk := fin_res fd h1 h2 hϖm
  have ck := char_res hlm
  have hr0 : ∀ a ∈ maximalIdeal (Aco E q N m), rr hOk (C a) = 0 := fun a ha => by
    rw [rr_C_eq_res_C]; rw [← hker] at ha; exact ha
  obtain ⟨D, a₀', e, d1, d2, d3, d4, d5, d6⟩ := dat_ex H.act H.ls H.lg H.lc hOk hJ hr0
  have M₀ := mid_L hJ
  have M₁ := mid_th M₀
  have Mt : ∀ (S : Type) [CommRing S], Mid (Level.triv S (Lth R.Y.L).K) (unitaryProductLevel₃ J₀) (unitaryProductLevel₃ R.D.J) := fun S _ => mid_triv M₁.h0 M₁.h1
  obtain ⟨X, oP, oL, oF, hCn⟩ := H.geo F R.Y.L.K hUn ⟨M₀.h1.trans (prod_integralGLSubgroup hOk), J₀, hJ.lev, M₀.h0⟩
    (H.neat F _ R.w₀ l Fact.out (by omega) hOk.fs.2.2 (not_sq_unr Fact.out hUnr _ hOk.fs.2.2) fun k hk i j =>
      hOk.neat _ ((mem_prod (D := R.D)).1 (M₀.h1 hk) _) i j)
  have dp := card_complexPlaces_pos₅ (F := F)
  have hrk : ∀ x, D.rk (MvPolynomial.X x) = rr hOk (MvPolynomial.X x) := fun x => by
    rw [← e, D.hr, MvPolynomial.map_X]
  have dF : ∀ j, LocalisationVanishes (RingHom.ker D.rk) (groupCohomology (Rep.res (borelU F).subtype (coef D.ak (ResidueField (Aco E q N m)) (unitaryRationalToAdelic F))) j) := fun j =>
    strat H.str H.ls H.lg H.lc hOk hJ (Mt _) D.ak d2 D.rk hrk _ (by simp) j
  have dL : ∀ j, LocalisationVanishes (RingHom.ker D.rk) (groupCohomology (Rep.res (klingen F).subtype (coef D.ak (ResidueField (Aco E q N m)) (unitaryRationalToAdelic F))) j) := fun j =>
    strat H.str H.ls H.lg H.lc hOk hJ (Mt _) D.ak d2 D.rk hrk _ (by simp) j
  have hTr := transp H.tr H.ls hOk hJ (Mt _) D.ak D.ak' d3 d4
  have hrkc : rr hOk = D.rk.comp (MvPolynomial.map (residue _)) := RingHom.ext fun t => by rw [← e]; exact D.hr t
  have hrO : ∀ o : OE E, rr hOk (C (algebraMap _ _ o)) = rs E o := fun o => by rw [rr_C_eq_res_C]; exact res_O hOk o
  have lowC := low H.act H.ls H.lg H.lc hOk hJ.sub hLow _ (Mt _) (open_of hOk hJ (Mt _)) fl hrO a₀' (fun w => cP (E := F) w) cP_comp_cc
    (fun _ => cP_good_of_not_mem hOk) (fun _ => split_of_cP_condition) (fun _ _ => conjPlace_mem_placesOver₈) qw_apply_cP d5 (ResidueField (Aco E q N m)) inferInstance inferInstance
    (4 * Fintype.card (AutomorphicRepresentationsGL.CP F) - 1) (by omega)
  have hD' : LocalisationVanishes (RingHom.ker D.rk) (coh D.ak' (ResidueField (Aco E q N m)) (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F) - 1)) := by
    obtain ⟨β, -, hβ⟩ := semi_eqv (coef a₀' (ResidueField (Aco E q N m)) (unitaryRationalToAdelic F)) (coef D.ak' (ResidueField (Aco E q N m)) (unitaryRationalToAdelic F)) (fnE _ a₀' D.ak') (fun _ _ => rfl)
      (4 * Fintype.card (AutomorphicRepresentationsGL.CP F) - 1)
    refine dies_ker_of_semilinear_equiv₂ D.rk _ β (fun t x => hβ t _ (fun f => fnE_smul_eq_map_residue_smul a₀' D.ak' d6 t f) x) ?_
    rw [← hrkc]; exact lowC
  have hQ : ∀ c, Finite (QuotientByPowerSMul Nd (algebraMap (OE E) (Aco E q N m) ϖ) c) := fun c => by
    have := fin_quot fd h1 h2 c
    exact finite_quotient_of_finite_mod_pow Nd ϖ c
  have hDL : LocalisationVanishes (RingHom.ker D.r) (coh D.a (QuotientByPowerSMul Nd (algebraMap (OE E) (Aco E q N m) ϖ) 1) (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F) - 1)) := by
    have := hQ 1
    rw [e]
    exact low H.act H.ls H.lg H.lc hOk hJ.sub hLow _ M₀ (open_of hOk hJ M₀) fl hrO D.a id (fun _ => rfl) (fun _ h => h) (fun _ h => h)
      (fun _ _ h => h) (fun _ => rfl) d1 _ inferInstance inferInstance _ (by omega)
  have hϖ : algebraMap (OE E) (SphericalPolynomialRing R) ϖ ∈ RingHom.ker D.r := by
    rw [e, RingHom.mem_ker, MvPolynomial.algebraMap_apply]
    exact hr0 _ hϖm
  have hnz : ∀ x : (Aco E q N m), algebraMap (OE E) (Aco E q N m) ϖ * x = 0 → x = 0 := fun x hx => by
    rw [← Algebra.smul_def] at hx
    exact (smul_eq_zero.1 hx).resolve_left fun h => h0 (by rw [h]; rfl)
  have core := D.core (unitaryRationalToAdelic F) X H.abs H.sF H.sD H.tB H.tS H.tF H.lD H.dC H.sh hCn (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))
    (4 * Fintype.card (AutomorphicRepresentationsGL.CP F) - 1) (by omega) (by omega) rfl ϖ Nd hϖ fl.2.1 hnz (complO fd h0 h1) hQ (borelU F) (klingen F) oF oL dF dL hTr hD' hDL
  rw [e] at core
  exact ⟨D.a, ϖ, X, h0, h1, d1, oP, core⟩
end LocallySymmetricDeRham.StratumTorsionChase

open DerivedPatching.HeckePolynomialMap ArithmeticGroupCohomology.ShrunkenLevelCoefficientChange DerivedPatching.UnitaryDoubleCosetTransport in
set_option maxHeartbeats 1600000 in
theorem LocallySymmetricDeRham.s6int3_of (hDL : LocallySymmetricDeRham.LowDegreeVanishingCMField) (hAbs : ArithmeticGroupCohomology.IntegralDiagramChase) (hSF : ArithmeticGroupCohomology.SteinF) (hSD : ArithmeticGroupCohomology.SteinbergDevissage) (hStr : ArithmeticGroupCohomology.KlingenBorelStrataDie) (hTr : ArithmeticGroupCohomology.TranspU)
    (hTB : ArithmeticGroupCohomology.TopBd) (hTS : ArithmeticGroupCohomology.TopSt) (hGeo : ArithmeticGroupCohomology.ConnectedGeometryUnitary) (hSh : ArithmeticGroupCohomology.ShapiroLemma₃) (hN : ArithmeticGroupCohomology.NeatLevelUnitary) (hTF : ArithmeticGroupCohomology.TopFin) (hLD : ArithmeticGroupCohomology.LevDesc)
    (hDC : ArithmeticGroupCohomology.CharacterDevissage) (hA : ArithmeticGroupCohomology.ActMk) (hLS : ArithmeticGroupCohomology.LocStr) (hLG : ArithmeticGroupCohomology.LocGlob) (hLC : ArithmeticGroupCohomology.LocComm) (hAco : LocallySymmetricDeRham.CoeffRingLocalFreeReduced) : LocallySymmetricDeRham.S6int3 := by
  obtain ⟨C₀, hC₀⟩ := hDL
  refine ⟨max C₀ 2, fun l _ F _ _ E q N m R Λ _ _ bs us un lg fd hOk _ _ => ?_⟩
  have hLg : LocallySymmetricDeRham.IsLargeUnramifiedPrime C₀ l F := ⟨lt_of_le_of_lt (le_max_left _ _) lg.1, lg.2⟩
  have hl2 : 2 < l := lt_of_le_of_lt (le_max_right _ _) lg.1
  have hLow : LowAt l F E := fun A I _ _ L a V j ϖ y r Nm _ _ h1 h2 h3 h4 h5 h6 h7 =>
    hC₀ l F E A I L a V j ϖ y r Nm bs us un hLg fd h1 h2 h3 h4 h5 h6 h7
  have H : LocallySymmetricDeRham.StratumTorsionChase.DiagramChaseHypotheses := ⟨hAbs, hSF, hSD, hTB, hTS, hTF, hLD, hDC, hSh, hStr, hTr, hA, hLS, hLG, hLC, hGeo, hN⟩
  obtain ⟨a, ϖ, X, -, h1, d1, oP, f1, f2, f3⟩ := LocallySymmetricDeRham.StratumTorsionChase.torsion_smul_mem_range_toStratum H hLow un fd hOk hl2 lg.2 (hAco l E q N m fd hOk.pos).1
    (RingHom.ker (algebraMap (ArithmeticGroupCohomology.Aco E q N m) Λ))
  obtain ⟨J₀, hJ⟩ := exists_smallLevel hOk
  exact transfer hSh hOk a ϖ _ X h1 (act_cmp hA hLS hLG hLC hOk hJ a d1) oP _ _ f1 f2 f3
end
end
