import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FamiliesAtSplitPlaces
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.RamifiedTwistFixedFactor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArcExistence
namespace ArtinSoluble.L.Fix
open ArtinGalois.ReciprocityTheoremAssembly (FamilySystem CyclicExtensionSetting Spl Hat toHat)
open Polynomial IsLocalRing FixedPrimeDescent
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝓦 : FamilySystem p} [∀ i, B.Over (𝓦.D i).K.toSubgroup]

set_option maxHeartbeats 800000 in
theorem down_holds (exc : ArtinGalois.ReciprocityTheoremAssembly.CompletedLocalRingNormal) (hb : ArtinGalois.ReciprocityTheoremAssembly.HatBasic) (hL : 𝓦.Laws) (hM : MoreLaws 𝓦) (I : Imports B 𝓦) (𝔰 : CyclicExtensionSetting 𝓦)
    (h : 𝔰.Step1) : 𝔰.Down := by
  rintro y sheet unram _ j β ι ds rfl
  obtain ⟨δ, rfl, unr⟩ := h y sheet unram j β ι ds
  obtain ⟨bc, -, -, -, -, Hη, hH⟩ := ds
  obtain ⟨γ₀, piv⟩ := exists_pivot (B := B) hL hM 𝔰.h 𝔰.k 𝔰.C 𝔰.cuts 𝔰.splitAboveP (𝓦.ax _ _) 𝔰.spl 𝔰.tot
  have C₀ := (piv γ₀ (by rw [inv_mul_cancel]; exact one_mem _)).1
  obtain ⟨γ, near, arc⟩ := exists_arc (I.normRel 𝔰.i 𝔰.k) (I.through _ _) C₀.primeSet C₀.tame γ₀
  obtain ⟨C, πγ, pv, pv', -, simple⟩ := piv γ near
  clear piv near C₀
  have hπ (g : (𝓦.D 𝔰.i).GK) : ↑g ∈ (𝓦.D 𝔰.i').K ↔ piK 𝔰.C g = 1 := by
    rw [(hL.ext 𝔰.h).K]; exact (and_iff_right g.2).trans (𝔰.cuts.2 ⟨g, _⟩)
  have hp : (p : (𝓦.X 𝔰.i 𝔰.k j).T) ∈ δ.𝔭 := by simpa using δ.ovr.ge (p_mem 𝔰.a')
  have irr : (𝓦.ρ 𝔰.i' 𝔰.k).IrreducibleAt ⊤ (δ.𝔭.comap δ.β.b) := by
    have := irreducible_of_spans 𝔰.hr'.spans
    rw [𝔰.hr'.det, Det.irreducible_iff, Det.irreducibleAt_map] at this
    exact this.mono le_rfl fun x hx u => ((isHat hb 𝔰.a'.P).unit x).1 u (δ.ovr.le hx)
  have pull : δ.𝔭.comap δ.β.b = (𝓦.ax 𝔰.i 𝔰.k).P.comap (𝓦.bc 𝔰.h 𝔰.k).b := by
    rw [δ.ovr, ArtinGalois.ReciprocityTheoremAssembly.AxOn.P, ArtinGalois.ReciprocityTheoremAssembly.AxOn.red, 𝔰.pull.1]; rfl
  have : IsDomain (Hat δ.𝔭) := (exc p _ _ _ δ.𝔭 (𝓦.X 𝔰.i 𝔰.k j).cover hp).1
  obtain ⟨η₀, root⟩ := (HasPowerRoots.mat (f := p ^ 𝔰.n) (δ.r γ)).root (by
    rw [← map_pow, show (δ.r (γ ^ p ^ 𝔰.n)).charpolyRev = _ from δ.det ⟨_, C.pow_mem γ.2⟩, eval_one_map, pv'.root, map_zero])
    ((toHat δ.𝔭).comp (𝓦.X 𝔰.i 𝔰.k j).coefficientToHeckeAlgebra) (((hb _ δ.𝔭).2.1 inferInstance).comp (oT_injective _)) 𝔰.mu
  have key (z) (spl : Spl (𝓦.D 𝔰.i) z) (τ : (𝓦.D 𝔰.i).GK) (τI : ↑τ ∈ z.I) (πτ : piK 𝔰.C τ = .ofAdd 1)
      (unr : ∀ g : (𝓦.D 𝔰.i).GK, ↑g ∈ z.I → δ.r g = 1) (η) (deg : 0 < (Hη z η).natDegree) :
      ∃ S : Lev (𝓦.D 𝔰.i).K, ∀ 𝒞 (η₁ : Ups (p ^ 𝔰.n) →* (𝓦.cf 𝔰.k).Oˣ), Thick (𝓦.D 𝔰.i).K (ramKer (𝓦.D 𝔰.i).K ((𝓦.D 𝔰.i).pR ∪ 𝔰.C.Z)) 𝒞 →
        (∀ q ∈ 𝒞, Like (𝓦.D 𝔰.i).K ((𝓦.D 𝔰.i).pR ∪ 𝔰.C.Z) S.S γ q ∧
          ((𝓦.X 𝔰.i 𝔰.k j).H q.w).eval ((𝓦.X 𝔰.i 𝔰.k j).coefficientToHeckeAlgebra (η₁ (.ofAdd 1))) = 0) → η (.ofAdd 1) * η₀ (.ofAdd 1) = η₁ (.ofAdd 1) := by
    have : Fact (1 < p ^ 𝔰.n) := ⟨Nat.one_lt_pow 𝔰.pos.ne' (Fact.out : p.Prime).one_lt⟩
    have hz : z ∈ 𝔰.C.Z := ⟨spl.1, fun u => one_ne_zero (α := ZMod (p ^ 𝔰.n)) (πτ.symm.trans (u _ τI))⟩
    obtain ⟨prod, -, -, eu⟩ := hH z spl.1 fun x => (gen_pow x).elim fun n e =>
      ⟨Subgroup.inclusion (𝓦.D 𝔰.i).K_le_F (τ ^ n), z.I.pow_mem τI n, show piK 𝔰.C _ = _ by rw [map_pow, πτ, e]⟩
    obtain ⟨φ, hφ, hφ'⟩ := FixedPrimeDescent.exists_frob C.le (piK 𝔰.C) (fun g => (hπ g).2) τI πτ
    obtain ⟨S, α, hS, unit, oth⟩ := arc z hz φ hφ
    refine ⟨S, fun 𝒞 η₁ thick h𝒞 => by_contra fun ne => ?_⟩
    have ord {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] {P : Λ[X]} (h : P.map (residue Λ) ≠ 0) :=
      (α.disc Λ 1 0 (one_pow _)).choose.ord_poly (α.ord_φ Λ) h
    have ordp {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] {P : Λ[X]} (h : P.map (residue Λ) = (1 - X) ^ p) :
      α.ord Λ (at' B S φ P) = p := by rw [ord (h ▸ one_sub_ne p), h, mult_one_sub]
    obtain ⟨t, ht⟩ := I.desc 𝔰.h C.le 𝔰.k _ 𝔰.C 𝔰.cuts 𝔰.splitAboveP j δ.β bc δ.lev
    have kida (ν) : α.ord _ (atChar S (.id _) ν (t.Θ S)) = p := by
      obtain ⟨t₀, h₀⟩ := I.seed 𝔰.h C.le 𝔰.k _ 𝔰.C 𝔰.cuts 𝔰.splitAboveP
      refine ((ENat.mul_right_strictMono (Nat.cast_ne_zero.2 C.ne_zero) (ENat.coe_ne_top _)).injective
        ((t.kida (.id _) ν C.pow hS α).trans (t₀.kida (.id _) 1 C.pow hS α).symm)).trans ?_
      obtain ⟨u, e⟩ := (h₀ S hS).symm
      obtain ⟨v, hv, ev⟩ := α.eul_eq (H := LimitHeckePolynomial (𝓦.Y 𝔰.i 𝔰.k)) C.primeSet hz (fun h => (hS.deep z h spl.1.2).1 spl.1.1) hφ oth
        (fun w hw => by rw [LimitHeckePolynomial, coeff_map, ((𝓦.Y 𝔰.i 𝔰.k).H_deg w hw.1 (by simp [hL.lev])).1, map_one])
        fun g hg => congrArg (Polynomial.map _) ((𝓦.Y 𝔰.i 𝔰.k).H_smul z (by
          rw [hL.lev, Set.union_empty]; exact fun h => h.elim spl.1.2 fun h => ((𝓦.D 𝔰.i).R_deep z h).1 spl.1.1) g hg)
      have hu := congrArg (α.ord _) u.mul_inv
      rw [AddValuation.map_mul, AddValuation.map_one, add_eq_zero] at hu
      rw [← e, ev, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, unit, hv, hu.1, zero_add, zero_add, add_zero]
      exact ordp (by rw [LimitHeckePolynomial, Polynomial.map_map]; exact (FixedPrimeDescent.residual (𝓦.ax _ _) spl hφ _).2)
    have : IsLocalHom ((algebraMap _ (𝓦.X 𝔰.i 𝔰.k j).TW).comp δ.β.b) :=
      (RingHom.ext δ.β.hW : δ.β.bW.comp (algebraMap _ _) = (algebraMap _ _).comp δ.β.b) ▸ inferInstance
    obtain ⟨rP, rH⟩ := FixedPrimeDescent.residual 𝔰.a' (φ := ⟨φ, hφ'.1⟩) spl hφ' ((residue _).comp ((algebraMap _ (𝓦.X 𝔰.i 𝔰.k j).TW).comp δ.β.b))
    rw [← Polynomial.map_map] at rP rH
    obtain ⟨E0, E1⟩ := factor_root (P := (Hη z η).map (algebraMap _ _)) rH
      (natDegree_map_le.trans ((𝓦.Y 𝔰.i' 𝔰.k).H_deg z spl.1 (by simp [hL.lev])).2)
      (by rw [← Polynomial.map_map, prod]; exact Polynomial.map_dvd _ (finprod_mem_dvd η (Set.toFinite _))) (by
        have : Module.FaithfullyFlat (𝓦.X 𝔰.i 𝔰.k j).T (𝓦.X 𝔰.i 𝔰.k j).TW := .of_flat_of_isLocalHom
        rwa [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective _ _)])
    let o := Units.map (𝓦.X 𝔰.i 𝔰.k j).coefficientToHeckeAlgebra.toMonoidHom
    have := (ord_le C pv.good (fun g => (hπ g).1) πγ (I.normRel _ _) (I.kolyvaginClassOriginOfIsPivot _ _ _ pv') δ.β.hW (𝓦.X 𝔰.i 𝔰.k j).H t _
      (o.comp η) (o.comp η₀) (o.comp η₁) (by intro; rfl)
      (fun e => ne (Units.map_injective (oT_injective _) ((map_mul o _ _).trans (DFunLike.congr_fun e (.ofAdd 1))))) hS hz hφ hφ'.1 α
      ((kida _).trans_ne (ENat.coe_ne_top _)) (fun T hT => ht T hT z hz φ hφ η _ (eu η)) hp (isHat hb δ.𝔭) δ.rep δ.det (hL.r01 _ _).rho.lev irr root
      (fun m => simple (pull.le m)) thick h𝒞 (fun q hq => line_roots_of_pivot_pow hL hM bc C pv.good S (h𝒞 q hq).1) τI πτ unr
      fun k _ x e => FixedPrimeDescent.separable 𝔰.a' spl hφ' x (e.trans δ.ovr)).trans_eq (kida _)
    rw [ord E0, ordp rP, ← Nat.cast_add, Nat.cast_le] at this
    have := (rootMultiplicity_pos E0).2 E1
    omega
  refine Set.eq_empty_of_forall_notMem fun w hw => ?_
  obtain ⟨g, hg, rfl⟩ := not_not.1 (mt (𝔰.unr w) (δ.lev ((𝓦.X 𝔰.i 𝔰.k j).ram_le hw)).2)
  obtain ⟨-, ram, sym, -⟩ := hH _ 𝔰.spl.1 𝔰.tot
  obtain ⟨η, ne, deg⟩ := ram (((𝓦.X 𝔰.i 𝔰.k j).ram_set.stable.smul_mem_iff hg).1 hw)
  obtain ⟨S₁, h₁⟩ := key _ 𝔰.spl 𝔰.τ 𝔰.tau.1.1 𝔰.gen (fun g hg => unr g (.inl hg)) η deg
  obtain ⟨S₂, h₂⟩ := key _ (spl_smul 𝔰.spl (𝓦.D 𝔰.i).c_mem_F) ((𝓦.D 𝔰.i).cK 𝔰.τ) (Place.conj_mem_I_smul.2 𝔰.tau.1.1)
    (show 𝔰.C.π (⟨_, (𝓦.D 𝔰.i).c_mem_F⟩ * ⟨_, (𝓦.D 𝔰.i).K_le_F 𝔰.τ.2⟩ * ⟨_, (𝓦.D 𝔰.i).c_mem_F⟩⁻¹) = _ by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, 𝔰.gen]) (fun g hg => unr g (.inr hg)) η⁻¹ (deg.trans_eq (sym η).symm)
  have lev := S₁.level.union S₂.level.1
  obtain ⟨η₁, thick⟩ := exists_thick (((isLevel_pPlaces _).union ((𝓦.D 𝔰.i).R_primeSet.mono (𝓦.D 𝔰.i).K_le_F)).union C.primeSet) lev γ.2 pv.eps _
    fun q hq => (line_roots_of_pivot_pow hL hM bc C pv.good ⟨_, lev⟩ hq).root (by rw [eval_one_map, pv'.root, map_zero]) _ (oT_injective _) 𝔰.mu
  have e := mul_right_cancel ((h₁ _ η₁ thick fun q hq => ⟨like_mono hq.1 Set.subset_union_left, hq.2⟩).trans
    (h₂ _ η₁ thick fun q hq => ⟨like_mono hq.1 Set.subset_union_right, hq.2⟩).symm)
  exact ne (char_ext ((pow_eq_one_iff_of_coprime (Nat.coprime_two_left.2 (𝓦.D 𝔰.i).p_odd.pow)).1
    ⟨(sq _).trans (mul_eq_one_iff_eq_inv.2 e), char_pow η _⟩))

end ArtinSoluble.L.Fix
