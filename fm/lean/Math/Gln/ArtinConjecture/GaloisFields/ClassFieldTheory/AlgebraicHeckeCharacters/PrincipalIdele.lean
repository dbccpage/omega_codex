import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicHeckeCharacters.ValueStatement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicHeckeCharacters.FiniteIdeleValues
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FactorPlaces
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology
namespace ArtinGaloisProofs.RankOneValueAtP
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.AutZ

section padic
variable {p : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld}

theorem norm_p : ‖((p : ℕ) : DworkFamily.St.Ql p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (DworkFamily.St.Ql p)), norm_algebraMap', Padic.norm_p]

theorem p_lt_one : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem norm_int (τ : K →+* DworkFamily.St.Ql p) (z : 𝓞 K) : ‖τ (z : K)‖ ≤ 1 :=
  ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.norm_int (z.isIntegral_coe.map τ.toIntAlgHom)

theorem tau_le_one [NumberField K] {v : RamanujanSelberg.Pl K} {τ : K →+* DworkFamily.St.Ql p} (h : ArtinGalois.Fam.Ind τ v) {y : K}
    (hy : v.valuation K y ≤ 1) : ‖τ y‖ ≤ 1 := by
  obtain ⟨a, ⟨d, hd⟩, he⟩ := v.exists_primeCompl_mul_eq_of_integer y hy
  have h1 : ‖τ (d : K)‖ = 1 := le_antisymm (norm_int τ d) (not_lt.1 fun hlt => hd ((h d).2 hlt))
  have h2 : τ y * τ (d : K) = τ (a : K) := by rw [← map_mul]; exact congrArg τ he
  calc ‖τ y‖ = ‖τ y * τ (d : K)‖ := by rw [norm_mul, h1, mul_one]
    _ ≤ 1 := by rw [h2]; exact norm_int τ a

theorem tau_eq_one [NumberField K] {v : RamanujanSelberg.Pl K} {τ : K →+* DworkFamily.St.Ql p} (h : ArtinGalois.Fam.Ind τ v) {y : K}
    (hy : v.valuation K y = 1) : ‖τ y‖ = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [map_zero] at hy; exact zero_ne_one hy
  have h1 := tau_le_one h hy.le
  have h2 : ‖τ y⁻¹‖ ≤ 1 := tau_le_one h (by rw [map_inv₀, hy, inv_one])
  have e : ‖τ y‖ * ‖τ y⁻¹‖ = 1 := by
    rw [← norm_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, norm_one]
  refine le_antisymm h1 ?_
  by_contra hlt
  have hlt' : ‖τ y‖ < 1 := lt_of_not_ge hlt
  have h3 : ‖τ y‖ * ‖τ y⁻¹‖ < 1 := by
    calc ‖τ y‖ * ‖τ y⁻¹‖ ≤ ‖τ y‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt'
  rw [e] at h3; exact lt_irrefl _ h3

theorem tau_eq [NumberField K] {v : RamanujanSelberg.Pl K} {τ : K →+* DworkFamily.St.Ql p} (h : ArtinGalois.Fam.Ind τ v) {y z : K} (hz : z ≠ 0)
    (e : v.valuation K y = v.valuation K z) : ‖τ y‖ = ‖τ z‖ := by
  have hvz : v.valuation K z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  have h1 : v.valuation K (y / z) = 1 := by rw [map_div₀, e, div_self hvz]
  have h2 := tau_eq_one h h1
  have hn : ‖τ z‖ ≠ 0 := by rw [norm_ne_zero_iff]; exact (map_ne_zero τ).2 hz
  rw [map_div₀, norm_div] at h2
  exact (div_eq_one_iff_eq hn).1 h2

theorem ind_exists (τ : K →+* DworkFamily.St.Ql p) : ∃ v : RamanujanSelberg.Pl K, ArtinGalois.Fam.Ind τ v := by
  let I : Ideal (𝓞 K) :=
    { carrier := {x | ‖τ (x : K)‖ < 1}
      add_mem' := fun {a b} (ha : ‖τ (a : K)‖ < 1) (hb : ‖τ (b : K)‖ < 1) => by
        show ‖τ ((a + b : 𝓞 K) : K)‖ < 1
        push_cast
        rw [map_add]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
      zero_mem' := by show ‖τ ((0 : 𝓞 K) : K)‖ < 1; simp
      smul_mem' := fun c x (hx : ‖τ (x : K)‖ < 1) => by
        show ‖τ ((c * x : 𝓞 K) : K)‖ < 1
        push_cast
        rw [map_mul, norm_mul]
        calc ‖τ (c : K)‖ * ‖τ (x : K)‖ ≤ 1 * ‖τ (x : K)‖ :=
              mul_le_mul_of_nonneg_right (norm_int τ c) (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hx }
  have hmem : ∀ x : 𝓞 K, x ∈ I ↔ ‖τ (x : K)‖ < 1 := fun x => Iff.rfl
  have hprime : I.IsPrime := by
    refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
    · have h1 : (1 : 𝓞 K) ∈ I := htop ▸ Submodule.mem_top
      rw [hmem] at h1; simp at h1
    · rw [hmem] at hxy
      rw [hmem, hmem]
      push_cast at hxy
      rw [map_mul, norm_mul] at hxy
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      have h4 := mul_le_mul hc.1 hc.2 zero_le_one (norm_nonneg _)
      rw [one_mul] at h4
      exact absurd hxy (not_lt.2 h4)
  have hp : ((p : ℕ) : 𝓞 K) ∈ I := by
    rw [hmem]; push_cast; rw [map_natCast, norm_p]; exact p_lt_one
  have hne : I ≠ ⊥ := by
    intro hb
    rw [hb, Submodule.mem_bot] at hp
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hp
  exact ⟨⟨I, hprime, hne⟩, fun x => hmem x⟩

theorem p_mem {v : RamanujanSelberg.Pl K} {τ : K →+* DworkFamily.St.Ql p} (h : ArtinGalois.Fam.Ind τ v) : ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := by
  rw [h]; push_cast; rw [map_natCast, norm_p]; exact p_lt_one

theorem norm_tau_p (τ : K →+* DworkFamily.St.Ql p) : ‖τ (p : K)‖ = (p : ℝ)⁻¹ := by
  rw [map_natCast, norm_p]

end padic

section fin
variable {K : Type} [Field K] [NumberField K]

theorem val_alg (v : RamanujanSelberg.Pl K) (k : K) :
    Valued.v (AutomorphicRepresentationsGL.ev v (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) k)) = v.valuation K k := by
  rw [AutomorphicRepresentationsGL.ev_alg]; exact v.valuedAdicCompletion_eq_valuation' k

theorem ev_finId_ne {u w : RamanujanSelberg.Pl K} (h : u ≠ w) (y : (AdelicSymplecticBasics.Fv K w)ˣ) :
    AutomorphicRepresentationsGL.ev u ((finId w y : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K) = 1 := by
  rw [ArtinGaloisProofs.LocalIdeleConjugation.finiteLocalIdele_eq_snd_localIdele]
  show AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd w 1 (y : AdelicSymplecticBasics.Fv K w)) = 1
  rw [AutomorphicRepresentationsGL.ev_update_ne h, map_one]

def Up (p : ℕ) : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ where
  carrier := {y | ∀ v : RamanujanSelberg.Pl K, (p : 𝓞 K) ∈ v.asIdeal →
    Valued.v (AutomorphicRepresentationsGL.ev v (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) ≤ 1 ∧ Valued.v (AutomorphicRepresentationsGL.ev v ((y⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) ≤ 1}
  mul_mem' := fun {a b} ha hb v hv => by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, map_mul, map_mul]; exact mul_le_one' (ha v hv).1 (hb v hv).1
    · rw [mul_inv_rev, Units.val_mul, map_mul, map_mul]; exact mul_le_one' (hb v hv).2 (ha v hv).2
  one_mem' := fun v _ => by simp
  inv_mem' := fun {a} ha v hv => by rw [inv_inv]; exact ⟨(ha v hv).2, (ha v hv).1⟩

theorem Up_val {p : ℕ} {y : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ} (hy : y ∈ Up p) {v : RamanujanSelberg.Pl K} (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    Valued.v (AutomorphicRepresentationsGL.ev v (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) = 1 := by
  have e : AutomorphicRepresentationsGL.ev v (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K) * AutomorphicRepresentationsGL.ev v ((y⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have e' : Valued.v (AutomorphicRepresentationsGL.ev v (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) * Valued.v (AutomorphicRepresentationsGL.ev v ((y⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) = 1 := by
    rw [← map_mul, e, map_one]
  refine le_antisymm (hy v hv).1 ?_
  calc (1 : _) = Valued.v (AutomorphicRepresentationsGL.ev v (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) * Valued.v (AutomorphicRepresentationsGL.ev v ((y⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := e'.symm
    _ ≤ Valued.v (AutomorphicRepresentationsGL.ev v (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) * 1 := mul_le_mul' le_rfl (hy v hv).2
    _ = Valued.v (AutomorphicRepresentationsGL.ev v (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := mul_one _

theorem Up_open (p : ℕ) (hp : p ≠ 0) : IsOpen (SetLike.coe (Up (K := K) p)) := by
  have hT : {v : RamanujanSelberg.Pl K | (p : 𝓞 K) ∈ v.asIdeal}.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) ?_).subset fun v hv => ?_
    · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hp
    · exact Ideal.dvd_span_singleton.2 hv
  have e : SetLike.coe (Up (K := K) p) = ⋂ v ∈ {v : RamanujanSelberg.Pl K | (p : 𝓞 K) ∈ v.asIdeal},
      ({y : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ | Valued.v (AutomorphicRepresentationsGL.ev v (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) ≤ 1} ∩
        {y : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ | Valued.v (AutomorphicRepresentationsGL.ev v ((y⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) ≤ 1}) := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact Iff.rfl
  rw [e]
  refine hT.isOpen_biInter fun v _ => IsOpen.inter ?_ ?_
  · exact (Valued.isOpen_valuationSubring (AdelicSymplecticBasics.Fv K v)).preimage ((AutomorphicRepresentationsGL.ev_cont v).comp Units.continuous_val)
  · exact (Valued.isOpen_valuationSubring (AdelicSymplecticBasics.Fv K v)).preimage
      ((AutomorphicRepresentationsGL.ev_cont v).comp Units.continuous_coe_inv)

theorem exists_beta (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (hk : IsUnitaryHeckeCharacter₆ c) (p : ℕ) (hp : p ≠ 0) (y : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) :
    ∃ (N : ℕ) (β : Kˣ), 0 < N ∧ c (ofFin y) ^ N = c (ofFin (ArtinGaloisProofs.LocalIdeleConjugation.prF β)) ∧
      ∀ v : RamanujanSelberg.Pl K, (p : 𝓞 K) ∈ v.asIdeal →
        v.valuation K (β : K) = Valued.v (AutomorphicRepresentationsGL.ev v (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) ^ N := by
  classical
  set μ := ArtinGaloisProofs.HeckeCharacterAlgebraicity.hcOf c hk
  set H0 : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := (ArtinGaloisProofs.LocalIdeleConjugation.muF μ).ker ⊓ Up p
  set H : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := H0 ⊔ (Units.map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)).toMonoidHom).range
  have hker : ∀ k ∈ (ArtinGaloisProofs.LocalIdeleConjugation.muF μ).ker, c (ofFin k) = 1 := fun k hk' => by
    have e : Circle.toUnits (c (ofFin k)) = 1 := hk'
    exact Subtype.ext (congrArg Units.val e)
  have hopen : IsOpen (H : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) := by
    refine Subgroup.isOpen_mono le_sup_left ?_
    rw [Subgroup.coe_inf]
    exact (ArtinGaloisProofs.LocalIdeleConjugation.hc_open μ).inter (Up_open p hp)
  have : Finite ((AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ ⧸ H) :=
    ArtinGaloisProofs.HeckeCharacterAlgebraicity.quot_finite H hopen fun x => Subgroup.mem_sup_right ⟨x, rfl⟩
  have hN : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  obtain ⟨a, ha, b, ⟨β, rfl⟩, hab⟩ := Subgroup.mem_sup.1 (H.pow_index_mem y)
  refine ⟨H.index, β, hN, ?_, fun v hv => ?_⟩
  · rw [← ArtinGaloisProofs.HeckeCharacterAlgebraicity.c_ofFin_pow, ← hab, ArtinGaloisProofs.HeckeCharacterAlgebraicity.c_ofFin_mul, hker a ha.1, one_mul]
    rfl
  · have hb : Units.map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)).toMonoidHom β = a⁻¹ * y ^ H.index := by
      rw [← hab]; group
    have e1 := congrArg (fun u : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ => AutomorphicRepresentationsGL.ev v (u : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) hb
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, Units.coe_map] at e1
    have e2 : Valued.v (AutomorphicRepresentationsGL.ev v ((a⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ K)) = 1 := Up_val ((Up p).inv_mem ha.2) hv
    rw [← val_alg]
    change Valued.v (AutomorphicRepresentationsGL.ev v ((algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)).toMonoidHom (β : K))) = _
    rw [e1, map_mul, map_pow, e2, one_mul]

end fin

end ArtinGaloisProofs.RankOneValueAtP
