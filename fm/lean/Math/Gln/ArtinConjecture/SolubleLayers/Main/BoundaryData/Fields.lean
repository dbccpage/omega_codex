import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.InvolutionAxis
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.PlacesAbovePrime
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WideLevels
noncomputable section
namespace ArtinSoluble.Main.BoundaryDataConstruction
open R.Construct
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti isOpen_Gal)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum LieOverSamePlace)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {S : R.Setting p} {Bz : Z.Base p}

variable (d10) in
structure IsReg (r : GQ) : Prop where
  mem : r ∈ Gal d10.Ω
  onE : quadChar (-(d2.q1 : ℚ)) r = -1
  cyc : Qb.conj⁻¹ * r ∈ Gal (DworkFamily.St.cyc p)
  notMem : r ∉ Gal d1.L
  second : Second d1 → IsSecond d10 r
  agree : ¬ Second d1 → ∀ x ∈ d9.K ⊔ d10.Ω, r x = Qb.conj x
  good : ∃ c, d9.IsAdaptedConjugation c ∧ ArtinGalois.Data.Good (p := p) d9.K c (r ^ 2)

structure Hyp (d10 : AuxiliaryFieldDatum d9) (S : R.Setting p) (Bz : Z.Base p) (g : GQ) : Prop where
  mem_K {x : 𝔾 p} : x ∈ S.K ↔ toAbsoluteGalois p x ∈ Gal d9.K
  mem_F {x : 𝔾 p} : x ∈ S.F ↔ toAbsoluteGalois p x ∈ Gal d9.F
  mem_E {x : 𝔾 p} : x ∈ S.E.E ↔ toAbsoluteGalois p x ∈ Gal d2.E
  P : ∃ v : QPlace, v.ideal = d3.P ∧ S.E.v = Place.ofQ p v
  c_L : toAbsoluteGalois p S.c ∈ Gal d1.L
  c1 : d1.Claims
  c7 : d7.Claims
  c9 : d9.Claims
  place : LieOverSamePlace d2.E (Bz.inducedPlace g).ideal d3.P

namespace Hyp
variable {g r : GQ} (h : Hyp d10 S Bz g) {x : 𝔾 p}
include h

theorem inOmega : InOmega d10 d9.F := ⟨h.c1, h.c9, fd_F _, le_rfl, d10.hΩ.1⟩

theorem isC {c} (hc : d9.IsAdaptedConjugation c) : c⁻¹ * toAbsoluteGalois p S.c ∈ Gal d9.K := by
  obtain ⟨hF, hL, ⟨c', cc, e⟩, -⟩ := hc
  obtain ⟨hk, hcyc⟩ := mem_sup.1 (R.Construct.agree e)
  have h1 := quadChar_eq_one.2 (mem_sup.1 (mem_sup.1 hk).1).1
  have h2 := mem_cyc_one.1 hcyc
  rw [map_mul, map_inv, inv_mul_eq_one] at h1 h2
  refine h.inOmega.mem_K.2 ⟨mul_mem (inv_mem hF) (h.mem_F.1 S.c_mem_F),
    mul_mem (inv_mem (mem_sup.1 (mem_sup.1 (mem_Gal.2 hL)).1).1) h.c_L, ?_, ?_⟩ <;> rw [map_mul, map_inv, inv_mul_eq_one]
  · rw [← h1, (h.inOmega.cx cc).2.2.1, eq_comm]
    exact (Int.units_eq_one_or _).resolve_left fun e => S.c_notMem_E (h.mem_E.2 (quadChar_eq_one.1 e))
  obtain ⟨ι, hι⟩ := cc
  obtain ⟨t, rfl⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC ι (Subsingleton.elim _ _)
  have : c' = t * toAbsoluteGalois p (complexConjugation p) * t⁻¹ := by
    rw [complexConjugation, toAbsGaloisRat_ofAbsGaloisRat]
    exact AlgEquiv.ext fun x => t.symm_apply_eq.1 (Qb.toC.injective ((hι x).trans (Qb.toComplex_conj _).symm))
  rw [← h2, this, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  exact Units.ext (congrArg (fun u : ℤ_[p]ˣ => PadicInt.toZMod u.1) (eps_complexConjugation.trans S.eps_c.symm))

theorem goodElt {c} (hc : d9.IsAdaptedConjugation c) (hg : ArtinGalois.Data.Good (p := p) d9.K c (toAbsoluteGalois p x)) : S.IsNontrivialInGamma x := by
  obtain ⟨hx, l, mul, cont, anti, ne⟩ := hg
  have m := fun g : S.GK => h.mem_K.1 g.2
  have l1 : l 1 = 0 := by simpa using mul 1 (one_mem _) 1 (one_mem _)
  have cont' : Continuous fun g : S.GK => l (toAbsoluteGalois p g) := cont.comp_continuous (by fun_prop) m
  have mul' : ∀ a b : S.GK, l (toAbsoluteGalois p (a * b : S.GK)) = l (toAbsoluteGalois p a) + l (toAbsoluteGalois p b) := fun a b => by
    simpa using mul _ (m a) _ (m b)
  refine ⟨h.mem_K.2 hx, fun e => ne (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 ((QuotientGroup.eq_one_iff
    (N := torKer S.K.toSubgroup S.c (pPlaces p)) _).1 e)
    fun g : S.GK => l (toAbsoluteGalois p g)) ⟨cont', mul', fun w hw g hg => ?_, fun a b e => ?_⟩)⟩
  · by_cases hd : w.IsDeep S.K
    · rw [Cheb.toAbsoluteGalois_eq_one_of_isMoving hd.1 hg, l1]
    exact C.Lev.IsHom.unram (T := Set.univ) ⟨mul', cont', by simp⟩ hw hd g hg
  obtain ⟨k, hk, ek⟩ : ∃ k ∈ Gal d9.K, toAbsoluteGalois p S.c = c * k := ⟨_, h.isC hc, by simp⟩
  have hm := mul_mem (mul_mem hk (m a)) (inv_mem hk)
  have := mul _ hm k hk
  rw [inv_mul_cancel_right, mul _ hk _ (m a), add_comm, add_left_inj] at this
  rw [this, ← anti _ hm]; simp [e, ek, mul_assoc]

theorem omega_le {F'} (hr : Relation.ReflTransGen D.IsStep S.F F') :
    F' ≤ S.F ∧ ∀ x, toAbsoluteGalois p x ∈ Gal d10.Ω → x ∈ F' := by
  induction hr with
  | refl => exact ⟨le_rfl, fun x hx => h.mem_F.2 (Gal_anti d10.hΩ.1 hx)⟩
  | @tail A A' _ st ih =>
    let π := (toAbsoluteGalois p).toMonoidHom
    have sj : Function.Surjective (toAbsoluteGalois p) := fun x => ⟨ofAbsGaloisRat _ x, toAbsGaloisRat_ofAbsGaloisRat ..⟩
    have e : (A'.toSubgroup.map π).comap π = A' := Subgroup.comap_map_eq_self st.fixed
    refine ⟨fun _ hx => ih.1 (st.galois.le hx), fun x hx => e.le (omega_step d10 (U := A.toSubgroup.map π) (U' := A'.toSubgroup.map π) ?_
      (Subgroup.map_mono st.galois.le) (Subgroup.map_le_iff_le_comap.2 fun _ hx => h.mem_F.1 (ih.1 hx))
      (sj.forall.2 fun x hx => ⟨x, ih.2 x hx, rfl⟩) ?_ (by rw [← Subgroup.relIndex_comap, e, st.degree]) hx)⟩
    · rw [← ((map_continuous (toAbsoluteGalois p)).isClosedMap.isQuotientMap (map_continuous _) sj).isOpen_preimage]
      exact Subgroup.isOpen_mono e.ge A'.isOpen
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨_, st.galois.conj_mem a ha b hb, by simp⟩

theorem loc_mem_decomposition_inf_galois {s} (hs : Bz.dec g s ∈ S.K) : Bz.loc g s ∈ DworkFamily.St.DecompositionGroupAt (Bz.inducedPlace g).ideal ⊓ DworkFamily.St.Gal (d2.k ⊔ d9.F) := by
  have := mem_sup.1 (mem_sup.1 (h.mem_K.1 hs)).1
  rw [Bz.toAbsoluteGalois_decomposition_eq_local] at this
  exact ⟨(Bz.inducedPlace g).D_eq.le ((Bz.mem_D_inducedPlace g).2 ⟨s, rfl⟩), mem_sup.2 ⟨(mem_sup.1 this.1).2, this.2⟩⟩

@[reducible] def fields (hr : IsReg d10 r) : D.Fields p :=
  have cc : Qb.conj ∈ Gal d10.Ω := mem_Gal.2 (d10.hΩ.2.2.1 _ ⟨Qb.toC, Qb.toComplex_conj⟩)
  { toSetting := S
    Ω := (Gal d10.Ω).comap (toAbsoluteGalois p).toMonoidHom
    Ω_fixed := fun x e => show toAbsoluteGalois p x ∈ Gal d10.Ω from e ▸ one_mem _
    Ω_galois := ⟨(h.omega_le .refl).2, fun a ha b hb => by simpa using conj_Ω d10 (h.mem_F.1 ha) hb⟩
    Ω_le := fun _ hr => (h.omega_le hr).2
    g₀ := ofAbsGaloisRat p r
    g₀_notMem := fun k => by simpa [hr.onE] using quadChar_eq_one.2 (h.mem_E.1 k)
    g₀_mem := by rw [Subgroup.mem_comap]; exact (toAbsGaloisRat_ofAbsGaloisRat (p := p) r).symm.subst (motive := (· ∈ Gal d10.Ω)) hr.mem
    eps_g₀ := by
      have : eps p (ofAbsGaloisRat p (Qb.conj⁻¹ * r)) = 1 := (congrArg (Cheb.padicCyclotomicCharacter₂ p) (toAbsGaloisRat_ofAbsGaloisRat _)).trans (omega_eps d10 (mul_mem (inv_mem cc) hr.mem) hr.cyc)
      simp only [map_mul, map_inv, inv_mul_eq_one] at this
      exact this.symm.trans (eps_complexConjugation ..)
    g₀_good := hr.good.elim fun c hc => h.goodElt hc.1 (by simpa [pow_two] using hc.2)
    𝔨 := LimitField.ofField p d7.kk
    𝔨_le := fun x hx => h.mem_E.2 (mem_sup.1 (mem_sup.1 (mem_sup.1 hx).1).1).1
    le_𝔨 := fun x hx => mem_sup.2 ⟨(mem_k (h.inOmega.gal_le_gal_subfield (h.mem_F.1 hx.1))).2 (quadChar_eq_one.2 (h.mem_E.1 hx.2)),
      Gal_anti h.inOmega.kkp_le_field (h.mem_F.1 hx.1)⟩
    w := Bz.place g
    w_mem := by
      obtain ⟨v, e, hv⟩ := h.P
      obtain ⟨t, ht, et⟩ := samePl_iff.1 (e ▸ h.place)
      exact ⟨ofAbsGaloisRat _ t, h.mem_E.2 (by simpa), by simp only [hv, Place.ofAbsGaloisRat_smul_ofQ, et]; rfl⟩
    loc := Bz.dec g
    isLoc := ⟨⟨Bz.emb g, fun s x => by rw [Bz.toAbsoluteGalois_decomposition_eq_local, Bz.emb_loc]⟩, Bz.dec_injective g,
      (Set.range_subset_iff.2 (Bz.dec_mem_D g)).antisymm fun _ => Bz.exists_dec g⟩
    f := 2 * d7.n0
    three_le := by have := d7.n0p.two_le; omega
    loc_mem := fun s => by rw [← BoundaryDataConstruction.loc_mem h.c7 h.place, ← Bz.toAbsoluteGalois_decomposition_eq_local]; rfl
    lubinTate := fun s hs x hx => by
      obtain ⟨z, hz, rfl⟩ := exists_preimage (Bz.emb g) (a := -p) (q_pos d7) (hx.trans (by simp))
      rw [← Bz.emb_loc, d9.large.2.2.2 _ (isOver (Bz.char_inducedPlace g)) z (by rwa [residueCard_eq_pow_two_mul h.c7 (Bz.char_inducedPlace g) h.place]) _ (h.loc_mem_decomposition_inf_galois hs)] }

end Hyp

open ArtinGalois.Data (AbsIrr Vax Cosets IsAbelianProPQuotient₂) in
theorem exists_reg (H : InOmega d10 d9.F) (ce : ArtinGalois.Data.CExists d9) (ax : ArtinGalois.Data.AxisExist d9) (b : ArtinGalois.Data.PropB2_4 d9 d10)
    {c₀ d a} (h₀ : c₀ ∈ H.ground.TotallyRealCompositum) (η₀ : H.ground.η c₀ = -1) (hW : IsAbelianProPQuotient₂ (p := p) (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c₀ d8.Pv d a) :
    ∃ (r : GQ) (t : Fin p → GQ), IsReg d10 r ∧ Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) t ∧
      AbsIrr (d9.K ⊔ d10.Ω) (fun g => (d8.r0 g).val) ∧ AbsIrr (d9.K ⊔ d10.Ω) (Vax t (d2.k ⊔ d9.F ⊔ d6.M) a) ∧
      (d8.r0 (r ^ 2)).val.charpoly.rootMultiplicity 1 = 1 ∧
      (Vax t (d2.k ⊔ d9.F ⊔ d6.M) a (r ^ 2)).charpoly.rootMultiplicity 1 = 1 := by
  obtain ⟨c, hc⟩ := ce
  have hm : c ∈ H.ground.TotallyRealCompositum := H.mem_ground_compositum_iff.2 ⟨hc.1, (mem_sup.1 (mem_Gal.2 hc.2.1)).2⟩
  have η : H.ground.η c = -1 := by
    obtain ⟨c', cc, e⟩ := hc.2.2.1
    have := quadChar_eq_one.2 (mem_sup.1 (mem_sup.1 (mem_sup.1 (agree e)).1).1).1
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm.trans (H.cx cc).2.2.1
  let v : QPlace := ⟨_, d8.hPv.1.1⟩
  have sm : ArtinGalois.Data.SmallV d8 d8.Pv := ⟨d8.hPv.1, ((samePl_iff (A := d2.k) (w := v) (v := ⟨_, d7.hfv.1.1⟩)).2 (((samePl_iff (w := v) (v := ⟨_, d7.hfv.1.1⟩)).1
    d8.hPv.2.1).imp fun _ h => ⟨(mem_sup.1 h.1).1, h.2⟩)).trans d7.hfv.2, d8.hPv.2.2⟩
  have orb := fun w => (H.orbit_iff (v := v) h₀ η₀ w).symm.trans (H.orbit_iff hm η w)
  have hW' : IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c d8.Pv d a := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hW
    refine ⟨h1, h2, ?_, fun P hP n1 n2 => h4 P hP n1 fun h => ((orb ⟨P, hP⟩).1 (.inr h)).elim n1 n2, h5,
      fun l h1 h2 h3 h4 => h6 l h1 h2 ?_ fun P hP n1 n2 => h4 P hP n1 fun h => ((orb ⟨P, hP⟩).2 (.inr h)).elim n1 n2⟩ <;>
      rw [H.M_eq] at h1 h2 h3 ⊢
    exacts [H.ground.anti_of_anti ⟨h1, h2⟩ h₀ η₀ hm η h3, H.ground.anti_of_anti ⟨h1, h2⟩ hm η h₀ η₀ h3]
  obtain ⟨t, ht⟩ := (ax c hc _ sm).2
  obtain ⟨⟨i1, i2⟩, -, h⟩ := b c hc _ sm d a hW' t ht
  obtain ⟨r, rF, e, good, h⟩ := h Qb.conj ⟨Qb.toC, Qb.toComplex_conj⟩
  by_cases two : Second d1
  · obtain ⟨x, n, s, good⟩ := two.exists H e hc η
    obtain ⟨e1, e2⟩ := Sec.same H (a := a) ⟨hW.hom, hW.cont⟩ (fun j => (mem_sup.1 (ht.1 j)).2) rF n
    exact ⟨r * x, t, ⟨s.mem, s.onE, s.cyc, s.notMem, fun _ => s, (absurd two ·), c, hc, good⟩, ht, i1, i2, by rwa [e1, e2]⟩
  have cc := R.Setting.Aux.isComplexConjugation_conj₇
  obtain ⟨rK, rΩ⟩ := mem_sup.1 (agree e)
  obtain ⟨-, rL, rE, -⟩ := H.mem_K.1 rK
  rw [map_mul, map_inv, inv_mul_eq_one] at rE
  exact ⟨r, t, ⟨(mul_mem_cancel_left (inv_mem (mem_Gal.2 (d10.hΩ.2.2.1 _ cc)))).1 rΩ, rE.symm.trans (H.cx cc).2.2.1, (mem_sup.1 rK).2,
    fun k => (H.cx cc).2.1 (inv_mem_iff.1 ((mul_mem_cancel_right k).1 rL)), (absurd · two), fun _ => e, c, hc, good⟩, ht, i1, i2, h⟩

end ArtinSoluble.Main.BoundaryDataConstruction
