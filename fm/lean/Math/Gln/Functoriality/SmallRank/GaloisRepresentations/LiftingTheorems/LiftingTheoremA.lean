import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.CrystallineWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
namespace LiftingFieldLattice
open PolarisedDeformation PolarisedDeformation.mh1
variable {l n : ℕ} [Fact l.Prime]

lemma regularAlgebraic_baseChange_of_tower (hUp : PolarisedDeformation.K.Up) {K K' : Fld} [NumberField K] [NumberField K'] {π : Cusp K (Fin n)}
    {π' : Cusp K' (Fin n)} (hK : Fd K) (t : FieldTower₃ K K') (uπ : π.Unitary) (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') :
    π.IsRegularAlgebraic → π'.IsRegularAlgebraic := fun ⟨a, ha⟩ =>
  ⟨fun τ => a (τ.comp (IntermediateField.inclusion bc.1).toRingHom), fun τ => by
    obtain ⟨ψ, hψ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
    have e : τ = rsC K' ψ := RingHom.ext fun a => (hψ a).symm
    subst e
    exact ⟨(ha _).1, ((hUp n K K' π π' hK t uπ uπ' bc).2.2.1 ψ).trans (ha _).2⟩⟩

theorem stage1 (hB : AutomorphyLifting.T.BfF) (hIm : PolarisedDeformation.H.ImUp) {K : Fld} {R : Rep n (Ol l)} (hK : Fd K)
    (rep : IsRep (Gal K) R) (big : Big K (red R)) :
    ∃ K₁, FieldTower₃ K K₁ ∧ IsDefiniteUnitaryBaseField l (n * n) K₁ ∧ Big K₁ (red R) := by
  have lp : l.Prime := Fact.out
  obtain ⟨X, fX, gX, KX, -, cX, hX⟩ := hIm l n K R hK rep
  obtain ⟨K₁, t1, -, dj, bf, -⟩ := (hB l (n * n) K lp).2.2 X hK fX
    ⟨hK.1.le.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨e, -, i⟩ := hX X K₁ le_rfl (le_of_fieldTower₃ t1) dj
  exact ⟨K₁, t1, bf, i big.1, e ▸ big.2.1, fun h z hz => le_of_fieldTower₃ t1 (big.2.2 h z hz)⟩
omit [Fact l.Prime] in
theorem off_of {B₀ B₁ : Finset ℕ} {P : Ideal Zb} (o : Off (insert l (B₀ ∪ B₁)) P) : Off B₀ P ∧ Off B₁ P :=
  ⟨fun p hp => o p (by simp [hp]), fun p hp => o p (by simp [hp])⟩

theorem _root_.AutomorphyLifting.liftA_of (hW : AutomorphyLifting.JacobiSumWeightsMetabelianRigidity) (hH : AutomorphyLifting.T.HarrisStepPrimeRank) (hD : AutomorphyLifting.TowerDescentOddRank) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF)
    (hT : AutomorphyLifting.T.Tow) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (hK : PolarisedDeformation.K.Kill)
    (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) : AutomorphyLifting.AutomorphyLiftingOddPrimeRank := by
  intro l n _ K _ ι π r R hp h2 hln fK cπ ra att lf hI hl
  have lp : l.Prime := Fact.out
  have n0 : 0 < n := hp.pos
  have on : Odd n := hp.odd_of_ne_two h2
  have n1 : 1 < n := hp.one_lt
  have uπ : π.Unitary := cπ.1
  have fdK : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨K₁, t1, bf1, big1⟩ := stage1 hB hIm fK lf.rep lf.big
  obtain ⟨B₀, hB₀⟩ := (hLo n K π ⊥ n0 fK uπ).2.2.1
  obtain ⟨B₁, hB₁⟩ := lf.ae
  obtain ⟨N₁, f1, hN₁⟩ := hIw n K π n0 fK uπ
  obtain ⟨N, fN, nN, KN, XN, hUn, hCr⟩ := field_ex (n := n) (l := l) hFl fdK
    (fd_sup f1 (fd_cyc (pow_pos lp.pos n))) lf.rep (insert l (B₀ ∪ B₁)) (by simp) hI fun P m h => (hl P m h).1
  generalize hBdef : insert l (B₀ ∪ B₁) = B at hUn
  have lB : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B P := fun P h o => o l (by simp [← hBdef]) lp h
  have oB : ∀ {P : Ideal Zb}, Off B P → Off B₀ P ∧ Off B₁ P := fun o => off_of (hBdef ▸ o)
  obtain ⟨K₂, t2, f2, tb, -, bg2, -⟩ := hT l n K₁ N R B ∅ bf1.fd
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t1))) fN (Finset.disjoint_empty_right _)
  have big2 := bg2 big1
  have t12 : FieldTower₃ K K₂ := t1.trans t2
  have : FiniteDimensional ℚ K₂ := f2.1.fd
  have : FiniteDimensional ℚ N := fN
  have : NumberField K₂ := { to_charZero := inferInstance, to_finiteDimensional := f2.1.fd }
  have irr2 : Irr (Gal K₂) (red r) :=
    (Irr.mono big2.1 inf_le_left).iso (lf.iso.mono (Gal_anti (le_of_fieldTower₃ t12)))
  obtain ⟨π₂, u2, bc2⟩ := hBc l n K K₂ ι π (hf n) r n0 t12 uπ att (TensorProductLifting.irr_gen irr2)
  have att2 : IsAttachedIntegerExponent π₂ ι (hf n) r := ((hAt l n K ι π (hf n) r n0 uπ att).1 K₂ π₂ (le_of_fieldTower₃ t12)).1 bc2
  have up2 := hUp n K K₂ π π₂ fK t12 uπ u2 bc2
  have sph2 : ∀ P : Ideal Zb, Off B P → P.IsMaximal → Sph π₂ P := fun P o m =>
    (up2.2.2.2.2.2.2 P).2.1 (hB₀ P m (oB o).1)
  have rg : Rg π₂ := ⟨on, n1, f2, up2.2.1 cπ, regularAlgebraic_baseChange_of_tower hUp fK t12 uπ u2 bc2 ra, fun P m => by
    by_cases o : Off B P
    · exact .inr (sph2 P o m)
    · exact .inl (tb P m o).1⟩
  have bf2 : IsDefiniteUnitaryBaseField l (n * n) K₂ := (hB l (n * n) K₁ lp).1 K₂ bf1 t2
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P}
  have dv : IsSplitPlaceSetAwayFromEll l K₂ U := ⟨fun _ h => h.1, fun P h => (tb P h.1 h.2.1).1, fun P h => h.2.2,
    ⟨B, fun P h => h.2.1⟩, fun P h g _ => ⟨max_smul h.1 g, by rw [off_smul]; exact h.2.1,
      by rw [nat_smul_mem]; exact h.2.2⟩⟩
  obtain ⟨π₃, r₃, c3, ap3, at3, iso3, loc3⟩ := hW l n n K₂ ι π₂ r U rg
    ((hB l (n * n) K₂ lp).2.1 n (Nat.le_mul_self n) bf2) n0 att2 irr2 dv
    (fun P h => ⟨hN₁ K₂ π₂ t12 u2 bc2 P h.1 (((tb P h.1 h.2.1).2).trans (Gal_anti (le_sup_left.trans XN))),
      ((tb P h.1 h.2.1).2).trans (Gal_anti (le_sup_right.trans XN))⟩)
    (fun P m h => by
      have := m
      exact (hCr P m h).2.trans (qq_le_of_local_galois_fixes (tb P m (lB P h)).2))
    (fun P m hU h => sph2 P (by
      by_contra o
      exact hU ⟨m, o, h⟩) m)
  have sm : ∀ P : Ideal Zb, Off B P → (l : Zb) ∉ P := fun P o h => lB P h o
  obtain ⟨N₃, f3, -, hk⟩ := hK n K₂ π₃ {P | P.IsMaximal ∧ ¬ Off B P} B f2 c3.1 fun P h => h.2
  obtain ⟨K₃, t3, f3', tb3, -, bg3, -⟩ := hT l n K₂ N₃ R B ∅ f2
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t12))) f3 (Finset.disjoint_empty_right _)
  have big3 := bg3 big2
  have t13 : FieldTower₃ K K₃ := t12.trans t3
  have : FiniteDimensional ℚ K₃ := f3'.1.fd
  have : NumberField K₃ := { to_charZero := inferInstance, to_finiteDimensional := f3'.1.fd }
  have le23 : K₂ ≤ K₃ := le_of_fieldTower₃ t3
  have le13 : K ≤ K₃ := le_of_fieldTower₃ t13
  have isoR : AutomorphyLiftingStatement.Iso (Gal K₃) (red R) (red r₃) :=
    (lf.iso.mono (Gal_anti le13)).trans (iso3.mono (Gal_anti le23)).symm
  obtain ⟨π₄, u4, bc4⟩ := hBc l n K₂ K₃ ι π₃ (hf n) r₃ n0 t3 c3.1 at3
    (TensorProductLifting.irr_gen ((Irr.mono big3.1 inf_le_left).iso isoR))
  have at4 : IsAttachedIntegerExponent π₄ ι (hf n) r₃ := ((hAt l n K₂ ι π₃ (hf n) r₃ n0 c3.1 at3).1 K₃ π₄ le23).1 bc4
  have up4 := hUp n K₂ K₃ π₃ π₄ f2 t3 c3.1 u4 bc4
  have sph4 : ∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P := fun P m => by
    by_cases o : Off B P
    · exact (up4.2.2.2.2.2.2 P).2.1 ((loc3 P m).2 (fun h => h.2.1 o) (sm P o))
    · refine (hk K₃ π₄ t3 u4 bc4 P ⟨m, o⟩ (tb3 P m o).2).1 ((loc3 P m).1 ?_)
      by_cases h : (l : Zb) ∈ P
      · exact .inr h
      · exact .inl ⟨m, o, h⟩
  have bf3 : IsDefiniteUnitaryBaseField l (n * n) K₃ := (hB l (n * n) K₂ lp).1 K₃ bf2 t3
  have he : 2 * ((n - 1) / 2) = n - 1 := by
    obtain ⟨k, rfl⟩ := on
    omega
  have pol3 : Pol (kp K₃) K₃ (eps l) (gen R) := by
    have := polarisedExponent_of_le fK.1 f3'.1 le13 lf.pol he
    rw [he] at this
    exact this
  have tg : Tgt K₃ R r₃ ∅ := ⟨lf.rep.mono (Gal_anti le13), pol3, isoR, fun P m _ h g hg => by
    by_cases o : Off B P
    · exact hB₁ P m (oB o).2 g ⟨hg.1, Gal_anti le13 hg.2⟩
    · exact hUn P m o h g ⟨⟨hg.1, Gal_anti le13 hg.2⟩,
        (tb P m o).2 ⟨Ine_le_Dec P hg.1, Gal_anti le23 hg.2⟩⟩⟩
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  have cr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K₃ P R ∧ PadicHodge.D.dR n l K₃ P R (eta l n) :=
    fun P m h => by
      have r3 : IsRep (loc K₃ P) R := lf.rep.mono (loc_le.trans (Gal_anti le13))
      refine ⟨(Lw.res n l N K₃ P R R ⟨fN, m, h⟩ ⟨f3'.1.fd, m, h⟩
        (fun x hx => ⟨hx.1, (tb P m (lB P h)).2 (loc_mono le23 hx)⟩)
        (lf.rep.mono (loc_le.trans (Gal_anti KN))) r3 (.refl _ _)).1 (hCr P m h).1, ?_⟩
      exact (Lw.res n l K K₃ P R R ⟨fdK, m, h⟩ ⟨f3'.1.fd, m, h⟩ (loc_mono le13)
        (lf.rep.mono loc_le) r3 (.refl _ _)).2 _ (hl P m h).2
  obtain ⟨M, _, A, t4, irrM, w0, attA⟩ := hH l n K₃ ι π₄ r₃ R hp h2 hln bf3 (up4.2.1 c3)
    ((up4.2.2.2.2.2.1 n).1 ap3) sph4 at4 tg big3 cr
  obtain ⟨π', cs, -, -, at', w⟩ := hD l n ((n - 1) / 2) K M ι A R on n1 fK (t13.trans t4) w0.1 ⟨0, w0.2⟩
    lf.rep lf.ae (by rw [he]; exact lf.pol) (TensorProductLifting.irr_gen irrM) attA
  exact ⟨π', ⟨cs, w w0.2⟩, at'⟩
end LiftingFieldLattice
end AutomorphyLifting
