import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.CoverSections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.TeichmullerApproximation
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
open Far Far.CoverSections in
set_option maxHeartbeats 800000 in
theorem nonempty_farguesFontaineRing {F : Model 𝔈 K} (Λ : Legs F) : Nonempty (FarguesFontaineRing Λ) := by
  have lt : F.m < F.m + F.a := Nat.lt_add_of_pos_right F.m.succ_pos
  have h1 := Λ.T.isStd 0 Λ.T.pos
  have ha := Λ.T.isStd _ lt
  have I : Λ.B1.D.IsMor Λ.B1.D (CompletedUnramifiedIntegers p K) (AddEquiv.refl _) := Disc.isMor_id
  have L := leg Λ.T (P := LegDisc Λ (Fin F.a)) fun _ _ => rfl
  have Fm {R I' J : Type} [CommRing R] [Algebra ℂ_[p] R] (y : I' → Hol Λ.B1.D →ₐ[ℂ_[p]] R) (x : J → Hol (EntryDisc F) →ₐ[ℂ_[p]] R) {Z}
      (a : ∀ i, Set.MapsTo (Pt.comap (y i)) Z (spec _)) (b : ∀ i, Set.MapsTo (Pt.comap (x i)) Z (spec _)) :=
    aeval_mem_families (U := Λ.U) (Z := Z) (w := fun _ φ => Sum.elim (fun i => sec (tiltCoordinates Λ.U Λ.B1.D (AddEquiv.refl _) (φ.comp (y i))))
      fun j => sec (tiltCoordinates Λ.U (Λ.T.G _ lt.le).D Λ.iso.symm (φ.comp (x j)))) (Sum.rec (fun i => sec_coord_mem_families I _ (a i)) fun i => sec_coord_mem_families Λ.mor_symm _ (b i))
  refine ⟨{
    B := fun Ω => (ut Λ.U Ω).P.B
    ring := fun _ => normedB
    algebra := fun _ => algB
    ultra := fun Ω => IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm ((ut Λ.U Ω).P.N_add 0)
    normMul := fun Ω => ⟨((ut Λ.U Ω).P.N 0).map_mul⟩
    normOne := fun Ω => ⟨((ut Λ.U Ω).P.N 0).map_one⟩
    W := fun Ω => (ut Λ.U Ω).P.E 1
    one := fun φ => sec (tiltCoordinates Λ.U Λ.B1.D (AddEquiv.refl _) φ)
    ent := fun φ => sec (tiltCoordinates Λ.U (Λ.T.G _ lt.le).D Λ.iso.symm φ)
    isSec_one := fun Ω => ⟨bij _ I I h1 fun _ => sec_surj h1, CoverSections.add _ I I h1, CoverSections.smul _ I I h1 fun _ _ => rfl⟩
    isSec_ent := fun Ω => ⟨by rw [Per.E_pow]; exact bij _ Λ.mor_symm Λ.mor ha (surj Λ.T lt (P := LegDisc Λ (Fin F.a)) fun _ _ => rfl),
      CoverSections.add _ Λ.mor_symm Λ.mor ha, CoverSections.smul _ Λ.mor_symm Λ.mor ha Λ.iso_smul⟩
    ent_prod := fun φ s => ?_
    l := fun Ω σ => (ut Λ.U Ω).l (cEmb σ)
    l_const := fun Ω σ => (ut Λ.U Ω).l_const _
    l_one := fun σ φ s => (rep h1 I _).l_eq s _ (Hol.ev_mk (Disc.mem_hol (Λ.B1.q_mem _)))
    l_ent := fun σ φ s => ?_
    bdd_one := bdd Λ.U _ I I
    bdd_ent := bdd Λ.U _ Λ.mor_symm Λ.mor
    cont := fun R _ _ _ _ y x P Z a b => cont (Fm y x a b P)
    div := fun R _ _ _ _ y x P Z a b c i n => ?_
    factor := fun Ω j c m => Per.factor _ ((Per.E_pow _ _).le m)
    eval := fun M₀ h => (Per.eval Λ.U h).imp fun M H Ω y m l _ => by simp only [(ut Λ.U Ω).P.E_pow]; exact H _ _ (ut Λ.U Ω).P y m l }⟩
  · rw [coord_comp_pull (χ := Λ.prod) Λ.mor_symm (Λ.mor.comp (prod_spec Λ.T _ lt.le id L).1)]
    simp only [Legs.prod, AddEquiv.symm_apply_apply]
    exact (sec_prod Λ.T lt (fun _ _ => rfl) s).trans (Finset.prod_congr rfl fun i _ => congrArg sec (coord_comp_pull I (L i) φ).symm)
  · have q := (Λ.mor_symm.mono le_top).comp_mem (Disc.mem_hol ((Λ.T.G _ lt.le).q_mem (cEmb σ)))
    rw [(rep ha Λ.mor_symm _).l_eq s _ (Hol.ev_mk q), ← map_smul]
    refine congrArg φ (Hol.ext fun x => ?_)
    have e : F.l σ = Λ.c σ • ((Λ.T.G _ lt.le).q (cEmb σ) ∘ Λ.iso.symm) := funext fun x => by simpa using Λ.l_iso σ (Λ.iso.symm x)
    rw [map_smul, lA, e, Hol.ev_mk ((holAlg _).smul_mem q _)]
    exact congrArg (Λ.c σ • ·) (Hol.ev_mk q x)
  obtain ⟨f, A, B⟩ := CoverSections.div (Fm y x a b P) c (toTilt Λ.U (y i) (a i) ⟨_, Tower₄.Hol.coord 0⟩) _ (fun ξ => norm_co (φ := ξ.φ.comp (y i)) 0) n
    fun ξ => flat_lt (φ := ξ.φ.comp (y i)) (a i ξ.mem) (.coord 0) fun _ => Tower₄.co_lt _ _ _
  refine ⟨f, A, ?_⟩
  rintro Ω φ s j _ m rfl
  rw [B ⟨Ω, φ, s⟩ j ((Per.E_pow _ _).le m), Per.E_pow, sec, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]; rfl
end ArtinSoluble.L.BerkovichSpaces
