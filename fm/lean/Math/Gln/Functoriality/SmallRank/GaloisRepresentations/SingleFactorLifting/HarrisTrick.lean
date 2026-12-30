import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.HarrisTrick
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace b2
open mh1

theorem sim_at1 (hSim : K.Sim) {l m c : ℕ} [Fact l.Prime] {L : Fld} {Q : Ideal Zb}
    (t : LocalLiftingRing.At l L Q) {ra rb : Rep m (Ol l)} {Wt Wf : Rep c (Ol l)}
    {x y : Fin m → G → (Ol l)ˣ} {α α' : Fin c → G → (Ol l)ˣ}
    (ira : IsRep (loc L Q) ra) (irb : IsRep (loc L Q) rb) 
    (iwt : IsRep (loc L Q) Wt) (iwf : IsRep (loc L Q) Wf)
    (sa : simB PadicHodge.D m l L Q ra (TensorProductLifting.dg x)) (sb : simB PadicHodge.D m l L Q rb (TensorProductLifting.dg y))
    (cx : PadicHodge.D.cris m l L Q (TensorProductLifting.dg x))
    (cWt : PadicHodge.D.cris c l L Q Wt) (cWf : PadicHodge.D.cris c l L Q Wf)
    (dt : ∀ g ∈ loc L Q, Wt g = TensorProductLifting.dg α g) (df : ∀ g ∈ loc L Q, Wf g = TensorProductLifting.dg α' g)
    (rt : ∀ g ∈ loc L Q, red Wt g = 1) (rf : ∀ g ∈ loc L Q, red Wf g = 1)
    (rx : ∀ g ∈ loc L Q, red (TensorProductLifting.dg x) g = 1) (ry : ∀ g ∈ loc L Q, red (TensorProductLifting.dg y) g = 1)
    (Φ : Equiv.Perm (Fin (m * c)))
    (he : ∀ u, ∀ g ∈ Ine Q ⊓ Gal L, x (finProdFinEquiv.symm u).1 g * α (finProdFinEquiv.symm u).2 g =
      y (finProdFinEquiv.symm (Φ u)).1 g * α' (finProdFinEquiv.symm (Φ u)).2 g) :
    simB PadicHodge.D (m * c) l L Q (tn ra Wt) (tn rb Wf) := by
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  have fd := t.1
  have hP := t.2.1
  have hl := t.2.2
  have sα : simB PadicHodge.D c l L Q Wt (TensorProductLifting.dg α) :=
    Kt.res fd le_rfl (.refl _ _) (TensorProductLifting.Iso.of_eq dt) (Kt.refl t iwt cWt)
  have sα' : simB PadicHodge.D c l L Q Wf (TensorProductLifting.dg α') :=
    Kt.res fd le_rfl (.refl _ _) (TensorProductLifting.Iso.of_eq df) (Kt.refl t iwf cWf)
  have s1 := (hSim l m c L Q ra Wt t ira iwt).2.2.2.1 _ _ sa sα
  have s2 := (hSim l m c L Q rb Wf t irb iwf).2.2.2.1 _ _ sb sα'
  have e1 := funext (tensor_dg_dg x α)
  have e2 := funext (tensor_dg_dg y α')
  obtain ⟨A, hA⟩ : ∃ A, A = fun (u : Fin (m * c)) g => x (finProdFinEquiv.symm u).1 g * α (finProdFinEquiv.symm u).2 g := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = fun (u : Fin (m * c)) g => y (finProdFinEquiv.symm u).1 g * α' (finProdFinEquiv.symm u).2 g := ⟨_, rfl⟩
  rw [← hA] at e1
  rw [← hB] at e2
  rw [e1] at s1
  rw [e2] at s2
  have rA := s1.2.2.2.1
  have rB := s2.2.2.2.1
  have rB' : IsRep (loc L Q) (TensorProductLifting.dg fun u => B (Φ u)) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun u => TensorProductLifting.isRep_diagonalCharacters_iff.1 rB (Φ u)
  have redA : ∀ g ∈ loc L Q, red (TensorProductLifting.dg A) g = 1 := fun g hg => by
    rw [← e1]
    exact reduction_tensorRep_eq_one (rx g hg) (by
      have := rt g hg
      simpa only [red, dt g hg] using this)
  have redB : ∀ g ∈ loc L Q, red (TensorProductLifting.dg fun u => B (Φ u)) g = 1 := fun g hg => by
    have : red (TensorProductLifting.dg B) g = 1 := by
      rw [← e2]
      exact reduction_tensorRep_eq_one (ry g hg) (by
        have := rf g hg
        simpa only [red, df g hg] using this)
    rw [reduction_diagonal, TensorProductLifting.diagonalCharacters_eq_one_iff] at this ⊢
    exact fun j => this (Φ j)
  have cA : PadicHodge.D.cris (m * c) l L Q (TensorProductLifting.dg A) := by
    rw [← e1]
    exact (hSim l m c L Q _ _ t sa.2.2.2.1 sα.2.2.2.1).1 cx ((Kt.L.res c l L L Q _ _ t t le_rfl iwt sα.2.2.2.1
      (TensorProductLifting.Iso.of_eq dt).gen).1 cWt)
  have sD := Kt.dg A (fun u => B (Φ u)) fd hP rA rB' (fun u g hg => by rw [hA, hB]; exact he u g hg)
    (fun g hg => by rw [redA g hg, redB g hg]) fun _ => cA
  have iB : Iso (loc L Q) (TensorProductLifting.dg B) (TensorProductLifting.dg fun u => B (Φ u)) :=
    (iso_repReindex Φ.symm (TensorProductLifting.dg B)).trans (TensorProductLifting.Iso.of_eq fun g _ => repReindex_dg Φ.symm B g)
  exact Kt.trans hl (Kt.trans hl s1 (Kt.res fd le_rfl (.refl _ _) iB.symm sD)) (Kt.symm s2)

theorem hsB (hFl : K.Fl) (hSim : K.Sim) (hFill : H.Fill) {l m k e' : ℕ} [Fact l.Prime] {uB : Bool → ℕ}
    {K X : Fld} {D : Set (Ideal Zb)} (ι : Ql l ≃+* ℂ) {rB : Bool → Rep m (Ol l)} (pm : Pk m k)
    (fdK : Fd K) (dv : IsSplitPlaceSetAwayFromEll l K D) (ne : D.Nonempty) (hq : ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD m])
    (kD : ∀ P ∈ D, (k : Zb) ∉ P) (rr : ∀ b, IsRep (Gal K) (rB b))
    (cb : ∀ b, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m l K P (rB b) ∧
      PadicHodge.D.dR m l K P (rB b) (hodgeTateArithProgression l m (uB b)))
    (fX : FiniteDimensional ℚ X) (gX : GalOver ⊥ X) (KX : K ≤ X)
    (kill : ∀ b, ∀ g ∈ Gal X, red (rB b) g = 1) :
    ∃ (L M Mt L₂ : Fld) (_ : NumberField M) (σ : Fin (m ^ 1 * k) → G) (θ : Bool → G → (Ol l)ˣ)
      (W : Bool → Rep (m ^ 1 * k) (Ol l)) (χ : Bool → Cusp M (Fin 1)) (T₁ : Finset (Ideal Zb)),
      FieldTower₃ K L ∧ LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K Mt X ∧ HarrisFields _ L M Mt L₂ σ ∧ (∀ P ∈ D, loc K P ≤ Gal L) ∧
      (∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal Mt, θ true g = θ false g) ∧
      (∃ P ∈ D, ∃ g ∈ Gal (kp K), ¬ Same (kp L) P (g • P)) ∧
      (∀ P ∈ D, GaloisComparison.qq Mt P = GaloisComparison.qq K P ^ k ∧ (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal K) = m) ∧
      (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧
      (∀ b, Fil L M Mt L₂ σ ι e' (centredTensorWeight m k (uB b) e') D (θ b) (W b) (χ b) ∧ ImW L (red (W b))) ∧
      GreenbergWilesCohomology.Reps (kp L) T₁ ∧ (∀ P ∈ T₁, (l : Zb) ∈ P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp L) P' P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) ∧
      ∀ Q ∈ T₁, simB PadicHodge.D (m * (m ^ 1 * k)) l L Q (tn (rB false) (W true)) (tn (rB true) (W false)) := by
  have lp : l.Prime := Fact.out
  have om : Odd m := pm.pm.odd_of_ne_two pm.m2
  have ok : Odd k := pm.pk.odd_of_ne_two pm.k2
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have : NumberField K := nf K
  choose N fN _ leN pN using fun b => exists_connects_crystalline_diagonal hFl fK (rr b) fun P h h' => (cb b P h h').1
  obtain ⟨N₀, f0, l0, n0, -⟩ := exists_normal' (fd_sup (fd_sup (fN false) (fN true)) fX)
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨K₁, t1, f1, dj1, sD, sL⟩ := enlarge2 hFl fdK fX gX' f0 n0 dv
  have le1 := le_of_fieldTower₃ t1
  have fK₁ : FiniteDimensional ℚ K₁ := f1.1.fd
  have : NumberField K₁ := nf K₁
  have lN : ∀ b, N b ≤ N₀ := fun b => by
    cases b
    · exact le_sup_left.trans (le_sup_left.trans l0)
    · exact le_sup_right.trans (le_sup_left.trans l0)
  have subN : ∀ b Q, Q.IsMaximal → (l : Zb) ∈ Q → loc K₁ Q ≤ Gal (N b) := fun b Q h h' =>
    (sL Q h h').2.trans (Gal_anti (lN b))
  have subX : ∀ Q, Q.IsMaximal → (l : Zb) ∈ Q → loc K₁ Q ≤ Gal X := fun Q h h' =>
    (sL Q h h').2.trans (Gal_anti (le_sup_right.trans l0))
  have ch : ∀ (b : Bool) (Q : Ideal Zb), ∃ (χ : Fin m → G → (Ol l)ˣ) (a : Fin m → (Qb →+* Ql l) → ℤ),
      (Q.IsMaximal ∧ (l : Zb) ∈ Q) → IsRep (loc K₁ Q) (TensorProductLifting.dg χ) ∧
      PadicHodge.D.cris m l K₁ Q (TensorProductLifting.dg χ) ∧ simB PadicHodge.D m l K₁ Q (rB b) (TensorProductLifting.dg χ) ∧
      (∀ g ∈ loc K₁ Q, red (TensorProductLifting.dg χ) g = 1) ∧
      (∀ i, IsRep (loc K₁ Q) (c1 (χ i)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (χ i)) ∧
        PadicHodge.D.dR 1 l K₁ Q (c1 (χ i)) fun τ => {a i τ}) ∧
      ∀ τ, Induces τ Q → (Finset.univ.val.map fun i => a i τ) = hodgeTateArithProgression l m (uB b) τ := fun b Q => by
    by_cases h : Q.IsMaximal ∧ (l : Zb) ∈ Q
    · obtain ⟨χ, a, p⟩ := chars hSim le1 fK fK₁ (fN b) h.1 h.2 (pN b Q h.1 h.2) (subN b Q h.1 h.2) (rr b)
        (cb b Q h.1 h.2).2 fun g hg => kill b g (subX Q h.1 h.2 hg)
      exact ⟨χ, a, fun _ => p⟩
    · exact ⟨fun _ _ => 1, fun _ _ => 0, fun z => (h z).elim⟩
  choose x a hx using ch
  obtain ⟨T, rT, tT, cT⟩ := reps_of hFl f1.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  have hout : ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K₁) T Q) := fun Q hm' =>
    ⟨fun h => cT Q ⟨hm', h⟩, fun h => by
      obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
      exact nat_mem_smul.2 (tT Q' hQ').2⟩
  choose θe hθ using fun b : ℤ => exists_eps (l := l) b
  obtain ⟨Bz, hBz⟩ : ∃ Bz : Fin k → ℤ, ∀ u, Bz u = ((e' : ℤ) - hf m) + m * ((u : ℕ) - hf k) := ⟨_, fun _ => rfl⟩
  have dv1 : IsSplitPlaceSetAwayFromEll l K₁ D := ⟨dv.max, fun P h => (sD P h).1, dv.ne, dv.fin, fun P h g hg =>
    dv.inv P h g (Gal_anti (maximalReal_mono le1) hg)⟩
  have lk1 : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P h => (sD P h).2 ▸ loc_le
  have q1 : ∀ P ∈ D, GaloisComparison.qq K₁ P = GaloisComparison.qq K P := fun P h => residueCard_eq_of_split₂ le1 (dv.max P h) (lk1 P h)
  have sim0 : ∀ Q ∈ T, ∀ b : ℤ, IsRep (loc K₁ Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K₁ Q (c1 (θe b)) (fun _ => {b}) := fun Q h b => by
    have rq : IsRep (loc K₁ Q) (rB true) := (rr true).mono (loc_le.trans (Gal_anti le1))
    exact (hSim l m m K₁ Q _ _ ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ rq rq).2.2.2.2.2.1 b (θe b) (hθ b)
  obtain ⟨L, M, Mt, L₂, _, σ, θ, W, χ, tL, -, dj2, dj3, har, sLL, hW1, hθ1, -, rich, hD, hred, hb⟩ :=
    hFill l m k 1 e' true K₁ (X ⊔ K₁) ι D ∅ T (fun b => centredTensorWeight m k (uB b) e')
      (fun b Q j τ => a b Q (pf m k j).1 τ + Bz (pf m k j).2)
      (fun b Q j g => x b Q (pf m k j).1 g * θe (Bz (pf m k j).2) g) pm.pm pm.m2 (.inr pm.pk) ok pm.km
      (by norm_num) (fun _ => rfl) f1 (fd_sup fX inferInstance)
      (galOver_sup f1.1 rfl gX (inf_le_left.trans le_sup_right)) dv1
      (fun Q h => by rw [q1 Q h]; exact hq Q h) kD ne ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
      (by simp) rT hout (fun Q h => (sL Q (tT Q h).1 (tT Q h).2).1) (fun b => wf_sym om ok)
      (fun b Q h τ hτ => by
        simp only [hBz]
        exact wf_ht ((hx b Q (tT Q h)).2.2.2.2.2 τ hτ))
      (fun b Q h j => by
        obtain ⟨-, -, -, rd, ci, -⟩ := hx b Q (tT Q h)
        obtain ⟨-, -, -, rd', -, -⟩ := hx true Q (tT Q h)
        obtain ⟨c1, c2, c3⟩ := ci (pf m k j).1
        obtain ⟨d1, d2, d3⟩ := sim0 Q h (Bz (pf m k j).2)
        obtain ⟨e1, e2, e3⟩ := c1_mul hSim ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ c1 d1 c2 d2 c3 d3
        refine ⟨e1, e2, e3, fun g hg => ?_⟩
        have hg' : g ∈ loc K₁ Q := ⟨Ine_le_Dec Q hg.1, hg.2⟩
        rw [red_c1_mul (red_char (rd g hg') _), red_c1_mul (red_char (rd' g hg') _)])
  have fLd : FiniteDimensional ℚ L := har.fdL.1.fd
  have le2 := le_of_fieldTower₃ tL
  have leL := le1.trans le2
  obtain ⟨T₁, r₁, t₁, c₁⟩ := reps_of hFl har.fdL.1.tr.1
    (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2.1⟩
  refine ⟨L, M, Mt, L₂, ‹_›, σ, θ, W, χ, T₁, t1.trans tL, disj_trans dj1 (disj_mono dj2 le_sup_left),
    disj_trans dj1 (disj_mono dj3 le_sup_left), har, fun P h => (sD P h).2 ▸ sLL P (.inl h), hθ1, ?_, ?_, hred,
    fun b => ⟨(hb b).1, (hb b).2.1⟩, r₁, fun P h => (t₁ P h).2.1, ?_,
    fun P h h' => spl_mono f1.1 har.fdL.1 le2 (sL P h h').1, ?_⟩
  · obtain ⟨P, h, g, hg, n⟩ := rich
    exact ⟨P, h, g, Gal_anti (maximalReal_mono le1) hg, n⟩
  · intro P h
    obtain ⟨a', b⟩ := hD P h
    rw [q1 P h] at a'
    rw [inertia_inf_gal_eq_of_decomposition_le le1 (lk1 P h)] at b
    simpa using And.intro a' b
  · intro P hm hl
    obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out (cT P ⟨hm, hl⟩)
    by_cases hgK : g ∈ Gal K₁
    · obtain ⟨P', h', t, ht, e⟩ := not_out (c₁ _ ⟨hm, hl, Q, hQ, g, hgK, rfl⟩)
      exact ⟨P', h', t, ht, e⟩
    · obtain ⟨c, hc⟩ := mh1.exists_conj
      have cL : c ∈ Gal (kp L) := kb.conj_mem hc
      have cg : c * g ∈ Gal K₁ := f1.1.two c (kb.conj_mem hc) g hg (f1.1.cx c hc) hgK
      have hS : (c * g) • Q ∈ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q} :=
        ⟨smul_max _ (tT Q hQ).1, nat_mem_smul.2 (tT Q hQ).2, Q, hQ, _, cg, rfl⟩
      obtain ⟨P', h', t, ht, e⟩ := not_out (c₁ _ hS)
      refine ⟨P', h', c⁻¹ * t, mul_mem (inv_mem cL) ht, ?_⟩
      rw [mul_smul, ← e, ← mul_smul]
      simp
  · intro Q₁ hQ₁
    obtain ⟨mQ, lQ, Q, hQ, s, hs, rfl⟩ := t₁ Q₁ hQ₁
    obtain ⟨mQ₀, lQ₀⟩ := tT Q hQ
    obtain ⟨α, π₁, d1, e1⟩ := (hb true).2.2 Q hQ s hs
    obtain ⟨α', π₂, d2, e2⟩ := (hb false).2.2 Q hQ s hs
    obtain ⟨r0, c0, s0, rd0, -, -⟩ := hx false Q ⟨mQ₀, lQ₀⟩
    obtain ⟨r1, c1, s1, rd1, -, -⟩ := hx true Q ⟨mQ₀, lQ₀⟩
    obtain ⟨sa, ca, ra'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr false) r0 c0 s0 rd0
    obtain ⟨sb, -, rb'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr true) r1 c1 s1 rd1
    have iL : ∀ {n : ℕ} {ρ : Rep n (Ol l)}, IsRep (Gal K) ρ → IsRep (loc L (s • Q)) ρ := fun h =>
      h.mono (loc_le.trans (Gal_anti leL))
    refine sim_at1 hSim ⟨fLd, mQ, lQ⟩ (iL (rr false)) (iL (rr true)) ((hb true).1.rep.mono loc_le)
      ((hb false).1.rep.mono loc_le) sa sb ca ((hb true).1.ell _ mQ lQ).2.1 ((hb false).1.ell _ mQ lQ).2.1
      d1 d2 (hW1 rfl _ mQ lQ true) (hW1 rfl _ mQ lQ false) ra' rb' (phi (pf m k) π₁ π₂) fun u g hg => ?_
    rw [e1 _ g hg, e2 _ g hg]
    simp only [phi_fst, phi_snd]
    exact mul_left_comm _ _ _

end b2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace b2
open mh1
variable {l m k : ℕ} [Fact l.Prime]

lemma tile_mk (m k : ℕ) : multisetSumset (apM m (m * k)) (multisetSumset (apM m 1) (apM k m)) = apM (m * (m ^ 1 * k)) 1 := by
  have a := ke.sumset_arithProgression_mul m k 1
  have b := ke.sumset_arithProgression_mul (m * k) m 1
  simp only [one_mul] at a b
  rw [a, ke.multisetSumset_comm₃, b]
  congr 1
  ring

lemma tile_v {ua ub : ℕ} (hu : (ua = 1 ∧ ub = m * k) ∨ (ua = m * k ∧ ub = 1)) :
    multisetSumset (apM m ub) (multisetSumset (apM m ua) (apM k m)) = apM (m * (m ^ 1 * k)) 1 := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact tile_mk m k
  · rw [← ke.multisetSumset_assoc, ke.multisetSumset_comm₃ (apM m 1), ke.multisetSumset_assoc]
    exact tile_mk m k

lemma one_not_mem {P : Ideal Zb} (h : P.IsMaximal) : ((1 : ℕ) : Zb) ∉ P := fun z =>
  h.ne_top (Ideal.eq_top_of_isUnit_mem _ z (by simp))

lemma isSplitPlaceSetAwayFromEll_one {K : Fld} {D : Set (Ideal Zb)} (d : IsSplitPlaceSetAwayFromEll l K D) : IsSplitPlaceSetAwayFromEll 1 K D :=
  ⟨d.max, d.spl, fun _ h => one_not_mem (d.max _ h), d.fin, d.inv⟩

lemma isSplitPlaceSetAwayFromEll_one_empty {K : Fld} : IsSplitPlaceSetAwayFromEll 1 K ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩

lemma isTypedIwahoriForm_one_empty {K : Fld} [NumberField K] {n u : ℕ} {π : Cusp K (Fin n)} {D : Set (Ideal Zb)} (f : IsTypedIwahoriForm π u l D ∅) :
    IsTypedIwahoriForm π u 1 D ∅ :=
  ⟨f.rg, f.ap, fun P h => by
    obtain ⟨e, ϑ, p, j, -, t⟩ := f.ty P h
    exact ⟨e, ϑ, p, j, p.one_lt.ne', t⟩, f.sph, f.iwa⟩

theorem type_gal (hGt : K.InertialTypeCompatibility) {n c' : ℕ} {K L Mt : Fld} [NumberField K] [NumberField L] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {D : Set (Ideal Zb)} {P : Ideal Zb}
    (rg : Rg π) (kL : K ≤ L) (att : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P) (hP : P ∈ D) (t1 : HasLargePrimeOrderType π l P) (loL : loc K P ≤ Gal L)
    (cop : c'.Coprime n) (n0 : 0 < n) (hq : GaloisComparison.qq Mt P = GaloisComparison.qq L P ^ c') (le : Ine P ⊓ Gal Mt ≤ Ine P ⊓ Gal L)
    (i0 : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) ≠ 0) (hi : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) ≤ PrimeOrderBound n) :
    ∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ e ≠ l ∧ Tm L P e ϑ ∧ e.Coprime (GaloisComparison.qq L P) ∧
      orderOf (GaloisComparison.qq L P : ZMod e) = n ∧ Tm Mt P e ϑ ∧ orderOf (GaloisComparison.qq Mt P : ZMod e) = n ∧
      InT ι L P r (charPowerOrbit n (GaloisComparison.qq L P) ϑ) := by
  obtain ⟨e, ϑ, pe, je, ne, it⟩ := t1
  have hq' : GaloisComparison.qq L P = GaloisComparison.qq K P := residueCard_eq_of_split₂ kL (dv.max _ hP) loL
  have ie := inertia_inf_gal_eq_of_decomposition_le kL loL
  have tmL : Tm L P e ϑ := by
    have := it.1
    unfold Tm at this ⊢
    rw [ie]
    exact this
  obtain ⟨P', h', -, f⟩ := two_far two (dv.max _ hP)
  have inT := ((hGt l n K ι π r P P' rg att (dv.spl _ h') (sc _ h') (dv.ne _ h') f ss (dv.max _ hP) (dv.ne _ hP)).1 _ it.2.2.2).1
  have inL : InT ι L P r (charPowerOrbit n (GaloisComparison.qq L P) ϑ) := by
    obtain ⟨x, Y, e1, e2⟩ := inT
    exact ⟨x, Y, hq' ▸ e1, fun g hg => e2 g (ie ▸ hg)⟩
  have tmM : Tm Mt P e ϑ := tameType_of_relIndex_lt tmL pe le i0 (lt_of_le_of_lt hi je)
  have oL : orderOf (GaloisComparison.qq L P : ZMod e) = n := by rw [hq']; exact it.2.2.1
  have ord : orderOf (GaloisComparison.qq Mt P : ZMod e) = n := by
    rw [hq]
    push_cast
    rw [Nat.Coprime.orderOf_pow (by rw [oL]; exact cop.symm), oL]
  exact ⟨e, ϑ, pe, ne, tmL, hq' ▸ it.2.1, oL, tmM, ord, inL⟩

theorem no_sph (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility) {n u : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {D : Set (Ideal Zb)} (fm : IsTypedIwahoriForm π u l D ∅) (n0 : 0 < n)
    (att : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) :
    ∀ Q ∈ D, ¬ Sph π Q := fun Q h z => by
  have rg := fm.rg
  have sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := fm.ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo n0 rg.fd rg.conjSelfDual₂.1 t
  obtain ⟨P', h', -, f⟩ := two_far two (dv.max _ h)
  have cm : Cmp π ι r := (hG l n K ι π P' rg (dv.spl _ h') (sc _ h') (dv.ne _ h')).1 r att ss
  have un := (((cm.2 Q (dv.max Q h) ⟨P', dv.spl _ h', sc _ h', dv.ne _ h', f⟩).1 (dv.ne Q h)).1 z).1
  obtain ⟨e, ϑ, pe, -, -, it⟩ := fm.ty Q h
  have inT := ((hGt l n K ι π r Q P' rg att (dv.spl _ h') (sc _ h') (dv.ne _ h') f ss (dv.max _ h) (dv.ne _ h)).1 _ it.2.2.2).1
  exact not_unram n0 inT it.1 pe.one_lt un

theorem hasTypedTransfer_of_tower_descent (hDe : B.TowerDescent₃) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility) {ua : ℕ} {K F L : Fld} [NumberField K]
    [NumberField F] [NumberField L] {ι : Ql l ≃+* ℂ} {πa : Cusp K (Fin m)} {ra : Rep m (Ol l)} {D : Set (Ideal Zb)}
    {A' : Cusp L (Fin m)} (m0 : 0 < m) (u0 : 0 < ua) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (ov : IsSplitChainField K F D) (fa : IsTypedIwahoriForm πa ua l D ∅)
    (aa : IsAttachedIntegerExponent πa ι (hf m) ra) (sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)) (tw : FieldTower₃ F L) (lD : ∀ P ∈ D, loc F P ≤ Gal L)
    (bx : BXa πa A') (cj : ∀ P ∈ D, ∃ g ∈ Gal (kp F), IsSupercuspidalAt₂ A' (g • P) ∧ ∃ Y, IsPotentiallyPrincipalSeries A' (g • P) Y)
    (sp : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A' P) : HasTypedTransfer F πa D := by
  have ns := no_sph hLo hG hGt fa m0 aa sa dv two
  have sp' : ∀ P, Sph πa P → Sph A' P := fun P z => sp P z.1 fun h => ns P h z
  obtain ⟨A, bA, -, sA, dA⟩ := hDe m ua K F L πa A' D ∅ (isSplitPlaceSetAwayFromEll_one dv) two isSplitPlaceSetAwayFromEll_one_empty
    (by rw [Set.union_empty]; exact ov) fa.rg fa.ap (by rw [Set.union_empty]; exact (isTypedIwahoriForm_one_empty fa).ty) u0 tw lD bx cj
    (by simp) fun P z _ => sp' P z
  exact ⟨A, bA, fun P z => sA P z (sp' P z), fun P h => dA P (.inl h)⟩

end b2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace b2
open mh1
variable {l m k : ℕ} [Fact l.Prime]

theorem hs_L1 (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility)
    (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hL1 : L1r)
    {ua ub e' : ℕ} {K F L M Mt L₂ : Fld} [NumberField K] [NumberField F] [NumberField L] [NumberField M]
    {ι : Ql l ≃+* ℂ} {πa : Cusp K (Fin m)} {A₀ : Cusp F (Fin m)} {ra rb : Rep m (Ol l)}
    {D : Set (Ideal Zb)} {σ : Fin (m ^ 1 * k) → G} {θt θf : G → (Ol l)ˣ} {Wt Wf : Rep (m ^ 1 * k) (Ol l)}
    {χt χf : Cusp M (Fin 1)} {T₁ : Finset (Ideal Zb)} (pk : Pk m k)
    (hu : (ua = 1 ∧ ub = m * k) ∨ (ua = m * k ∧ ub = 1)) (dvK : IsSplitPlaceSetAwayFromEll l K D) (dv : IsSplitPlaceSetAwayFromEll l F D) (two : Two D ∅)
    (leF : K ≤ F) (loF : ∀ P ∈ D, loc K P ≤ Gal F) (fa : IsTypedIwahoriForm πa ua l D ∅) (f₀ : IsTypedIwahoriForm A₀ ub l D ∅)
    (aa : IsAttachedIntegerExponent πa ι (hf m) ra) (a₀ : IsAttachedIntegerExponent A₀ ι (hf m) rb)
    (sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)) (s₀ : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen rb)) (ei : Iso (Gal F) (red ra) (red rb))
    (hE : (m - 1) / 2 + e' = (m * (m ^ 1 * k) - 1) / 2)
    (tL : FieldTower₃ F L) (har : HarrisFields _ L M Mt L₂ σ) (lD : ∀ P ∈ D, loc F P ≤ Gal L)
    (hθ : ∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal Mt, θt g = θf g)
    (rich : ∃ P ∈ D, ∃ g ∈ Gal (kp F), ¬ Same (kp L) P (g • P))
    (hD : ∀ P ∈ D, GaloisComparison.qq Mt P = GaloisComparison.qq F P ^ k ∧ (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal F) = m)
    (hred : ∀ g ∈ Gal L, red Wf g = red Wt g)
    (filT : Fil L M Mt L₂ σ ι e' (centredTensorWeight m k ub e') D θt Wt χt)
    (filF : Fil L M Mt L₂ σ ι e' (centredTensorWeight m k ua e') D θf Wf χf) (imF : ImW L (red Wf))
    (r₁ : GreenbergWilesCohomology.Reps (kp L) T₁) (t₁ : ∀ P ∈ T₁, (l : Zb) ∈ P)
    (c₁ : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp L) P' P)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P)
    (sim : ∀ Q ∈ T₁, simB PadicHodge.D (m * (m ^ 1 * k)) l L Q (tn ra Wt) (tn rb Wf))
    (hiL : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ L) (imb : ImageBigOrPrimeToEll L (red rb))
    (irM : Irr (Gal Mt ⊓ Gal (cyc l)) (red rb))
    (bgb : l ∣ m ^ 1 * k → TameTaylorWilesSystems.IsBigSimpleModCentre (red rb '' (Gal L ⊓ Gal (cyc l) : Subgroup G))) :
    ∃ A' : Cusp L (Fin m), BXa πa A' ∧ (∀ P ∈ D, ∃ g ∈ Gal (kp F), IsSupercuspidalAt₂ A' (g • P) ∧ ∃ Y, IsPotentiallyPrincipalSeries A' (g • P) Y) ∧
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A' P := by
  have lp : l.Prime := Fact.out
  have inDefiniteUnitaryRange₂ := fa.rg
  have rg₀ := f₀.rg
  have fdK := inDefiniteUnitaryRange₂.fd
  have fdF := rg₀.fd
  have fL := har.fdL
  have fLd : FiniteDimensional ℚ L := inferInstance
  have leFL := le_of_fieldTower₃ tL
  have leL := leF.trans leFL
  have leML : Gal Mt ≤ Gal L := har.cap ▸ inf_le_left.trans (Gal_anti har.le)
  have om := inDefiniteUnitaryRange₂.odd
  have m0 : 0 < m := pk.pm.pos
  have hUa := inDefiniteUnitaryRange₂.conjSelfDual₂.1
  have hU₀ := rg₀.conjSelfDual₂.1
  have dvL : IsSplitPlaceSetAwayFromEll l L D := mt1.isSplitPlaceSetAwayFromEll_of_le fdF fL leFL dv
  have sca : ∀ P ∈ D, IsSupercuspidalAt₂ πa P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := fa.ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo m0 fdK hUa t
  have sc₀ : ∀ P ∈ D, IsSupercuspidalAt₂ A₀ P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := f₀.ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo m0 fdF hU₀ t
  obtain ⟨P₀, h0, -⟩ := id two
  obtain ⟨A₁, u₁, bc₀⟩ := hBc m F L A₀ P₀ m0 fdF tL hU₀ (sc₀ _ h0) (lD _ h0)
  obtain ⟨-, cs₁, -, -, -, uA₀, uP₀⟩ := hUp m F L A₀ A₁ fdF tL hU₀ u₁ bc₀
  have a₁' : IsAttachedIntegerExponent A₁ ι (hf m) rb := ((hAt l m F ι A₀ (hf m) rb m0 hU₀ a₀).1 L A₁ leFL).1 bc₀
  have hqL : ∀ Q ∈ D, GaloisComparison.qq Mt Q = GaloisComparison.qq L Q ^ k := fun Q h => by
    rw [(hD Q h).1, residueCard_eq_of_split₂ leFL (dv.max Q h) (lD Q h)]
  have iD : ∀ Q ∈ D, (Ine Q ⊓ Gal Mt).relIndex (Ine Q ⊓ Gal L) = m := fun Q h => by
    rw [inertia_inf_gal_eq_of_decomposition_le leFL (lD Q h)]; exact (hD Q h).2
  have leI : ∀ Q, Ine Q ⊓ Gal Mt ≤ Ine Q ⊓ Gal L := fun Q => inf_le_inf_left _ leML
  have ck : k.Coprime m := (Nat.coprime_primes pk.pk pk.pm).2 pk.km
  have bJ : m ≤ PrimeOrderBound m := mt1.le_primeOrderBound m
  have loL : ∀ Q ∈ D, loc K Q ≤ Gal L := fun Q h g hg => lD Q h ⟨hg.1, loF Q h hg⟩
  have tA := fun Q (h : Q ∈ D) => type_gal hGt (ι := ι) (Mt := Mt) (c' := k) inDefiniteUnitaryRange₂ leL aa sa dvK two sca h
    (fa.ty Q h) (loL Q h) ck m0 (hqL Q h) (leI Q) (by rw [iD Q h]; exact m0.ne') (by rw [iD Q h]; exact bJ)
  have tB := fun Q (h : Q ∈ D) => mt1.inertialType_orbit_over_both_fields hUp hGt (ι := ι) (Mt := Mt) (c' := k) rg₀ tL u₁ bc₀ a₀ s₀ dv two sc₀ h
    (f₀.ty Q h) (lD Q h) ck m0 (hqL Q h) (leI Q) (by rw [iD Q h]; exact m0.ne') (by rw [iD Q h]; exact bJ)
  have cma : Cmp πa ι ra := (hG l m K ι πa P₀ inDefiniteUnitaryRange₂ (dvK.spl _ h0) (sca _ h0) (dvK.ne _ h0)).1 ra aa sa
  have cmb : Cmp A₀ ι rb := (hG l m F ι A₀ P₀ rg₀ (dv.spl _ h0) (sc₀ _ h0) (dv.ne _ h0)).1 rb a₀ s₀
  obtain ⟨e, he⟩ : ∃ e, e = (m - 1) / 2 := ⟨_, rfl⟩
  have e1 : (e : ℤ) = hf m := by rw [he]
  have a₁ : IsAttachedIntegerExponent A₁ ι e rb := by rw [e1]; exact a₁'
  have hm2 : 2 * e = m - 1 := by
    obtain ⟨t, ht⟩ := om
    omega
  have hE' : (e + e' : ℤ) = hf (m * (m ^ 1 * k)) := by
    rw [he]; exact_mod_cast hE
  have ok : Odd k := pk.pk.odd_of_ne_two pk.k2
  have tileB : ∀ φ, multisetSumset (A₁.inf φ) (Finset.univ.val.map fun j => (((e' : ℤ) - centredTensorWeight m k ua e' j : ℤ) : ℂ)) =
      apM (m * (m ^ 1 * k)) 1 := fun φ => by
    rw [(uA₀ _).1 f₀.ap φ, wf_tile om ok]
    exact tile_v hu
  have tyK : ∀ Q ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType A₁ Q e₀ ϑ ∧ Tm Mt Q e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt Q : ZMod e₀) = m ∧ InT ι L Q rb (charPowerOrbit m (GaloisComparison.qq L Q) ϑ) := fun Q h => by
    obtain ⟨e₁, ϑ₁, p₁, -, l₁, y₁, a, b, -, i₁, -⟩ := tB Q h
    exact ⟨e₁, ϑ₁, fun z => l₁ ((Nat.prime_dvd_prime_iff_eq lp p₁).1 z).symm, y₁, a, b, i₁⟩
  have n1 : 1 < m := pk.pm.one_lt
  obtain ⟨B', w0, rgB, aB, cB, lB, box, -, kn⟩ := core1 (e := e) hInd hLo hG hShp har filF om n1 dvL two (cs₁ rg₀.conjSelfDual₂) a₁
    (polarisedExponent_of_le fdF.1 fL.1 leFL cmb.1 hm2) hE' tileB (fun Q h h' => (uP₀ Q).2.1 (f₀.sph Q h h' (by simp))) ell tyK
  have big : Big L (red (tn rb Wf)) := by
    obtain ⟨eb, ϑb, pb, jb, lb, yb, tmb, odb, cpb, inb, inMb⟩ := tB P₀ h0
    have mP := dv.max _ h0
    have nP := dv.ne _ h0
    exact ((hAdq l m _ L M Mt L₂ σ ι e' _ D θf Wf χf rb P₀ eb pk.pm pk.m2 hiL fLd (a₀.1.mono (Gal_anti leFL))
      ⟨pb, jb, lb, mP, nP, ϑb, yb.1, yb.2.1, yb.2.2.1, inb⟩ imb).2 har filF imF dvL h0
      ⟨pb, jb, lb, mP, nP, ϑb, tmb, cpb, odb, inMb⟩ bgb).1 irM
  have rρ : IsRep (Gal L) ra := aa.1.mono (Gal_anti leL)
  have rρ' : IsRep (Gal L) rb := a₀.1.mono (Gal_anti leFL)
  have div : ∀ Q ∈ D, DivAt False L Q (tn ra Wt) (tn rb Wf) ∧ Irr (loc Mt Q) (gen ra) ∧
      Irr (loc L Q) (gen (tn ra Wt)) := fun Q h => by
    obtain ⟨e₁, ϑ₁, n₁, i₁, t₁, o₁, j₁⟩ := tyK Q h
    obtain ⟨e₂, ϑ₂, p₂, l₂, a₂, c₂, d₂, b₂, f₂, g₂⟩ := tA Q h
    exact div_two hShp har filT filF dvL h (rρ.mono loc_le) (rρ'.mono loc_le)
      (fun z => l₂ ((Nat.prime_dvd_prime_iff_eq lp p₂).1 z).symm) n₁ a₂ b₂ c₂ d₂ f₂ g₂ i₁.1 t₁ i₁.2.1 i₁.2.2.1 o₁ j₁
  have polρ := polarisedExponent_of_le fdK.1 fL.1 leL cma.1 hm2
  have polR : Pol (kp L) L (eps l) (gen (tn ra Wt)) := by
    have := mt1.polarisation_tensor₂ polρ filT.pol
    have h3 : 2 * e + 2 * e' = m * (m ^ 1 * k) - 1 := by
      obtain ⟨t, ht⟩ := om.mul har.odd
      rw [he]
      omega
    rwa [h3] at this
  have oth : ∀ Q : Ideal Zb, Q.IsMaximal → HasOtherSupercuspidalPlace l πa Q := fun Q hQ => by
    obtain ⟨P', h', -, fr⟩ := two_far two hQ
    exact ⟨P', dvK.spl _ h', sca _ h', dvK.ne _ h', fr⟩
  have unrR : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram L P (tn ra Wt) := fun P hP h hl g hg => by
    have gK : g ∈ Ine P ⊓ Gal K := ⟨hg.1, Gal_anti leL hg.2⟩
    have u1 := (((cma.2 P hP (oth P hP)).1 hl).1 (fa.sph P hP h (by simp))).1 g gK
    exact mt1.tensor_eq_one_of_eq_one₂ _ _ _ u1 ((filT.out P hP h).2.2 hl g hg)
  obtain ⟨Q₀, hQ₀, g, hg, ns⟩ := rich
  have two3 := two_same_of_not_same_smul two dv.max hQ₀ (dv.inv Q₀ hQ₀ g hg) ns
  obtain ⟨B, ow, oa, os, ou⟩ := (hL1 l _ L ι B' _ D Q₀ T₁ (kn big.1) hQ₀ two3 big r₁ t₁ c₁).2 _
    ⟨mt1.isRep_tensor₂ rρ filT.rep, polR, iso_reduction_tensorRep (ei.mono (Gal_anti leFL))
      (TensorProductLifting.Iso.of_eq fun g h => (hred g h).symm), unrR⟩ (fun Q h => (div Q h).1) sim
  obtain ⟨A, rgA, attA, infA, lA⟩ := hUn l m _ e L M Mt L₂ σ ι e' _ D {P | Same (kp L) Q₀ P} θt Wt χt B B' A₁
    ra rb har filT om n1 dvL two3 ell hE' ow (fun P hP => by
      by_cases h : P ∈ D
      · exact .inl (dvL.spl P h)
      · exact .inr (os P hP h (by simp))) oa rρ polρ u₁ w0.1.1 a₁
    ⟨Wf, θf, χf, _, filF, aB, fun P h s hs g hg =>
      hθ _ (dv.inv P h s (Gal_anti (inf_le_left.trans leFL) hs)) g hg⟩ fun P h => by
        obtain ⟨e₀, ϑ, a, b, c, d, -⟩ := tyK P h
        exact ⟨⟨e₀, ϑ, a, b, c, d⟩, (div P h).2.1, (div P h).2.2, ou P h⟩
  have nz : (Finset.univ.val.map fun j => (((e' : ℤ) - centredTensorWeight m k ub e' j : ℤ) : ℂ)) ≠ 0 := fun z => by
    have c1 : Multiset.card (Finset.univ.val.map fun j => (((e' : ℤ) - centredTensorWeight m k ub e' j : ℤ) : ℂ)) = m ^ 1 * k := by
      rw [Multiset.card_map]; exact Finset.card_fin _
    rw [z] at c1
    exact har.odd.pos.ne' (c1.symm.trans Multiset.card_zero)
  have hu' : (ub = 1 ∧ ua = m * k) ∨ (ub = m * k ∧ ua = 1) := hu.symm.imp (fun x => ⟨x.2, x.1⟩) fun x => ⟨x.2, x.1⟩
  refine ⟨A, ⟨rgA.conjSelfDual₂, ((hAt l m K ι πa (hf m) ra m0 hUa aa).1 L A leL).2 (e1 ▸ attA), fun φ => ?_⟩, fun P h => ?_,
    fun P hP h => (lA P hP).1 h (os P hP h (by simp))⟩
  · rw [fa.ap]
    refine PolarisedDeformation.K.monomialIrreducibility_statement.2.1 _ _ _ nz ?_
    rw [infA, wf_tile om ok]
    exact (tile_v hu').symm
  · by_cases hx : Same (kp L) Q₀ P
    · obtain ⟨t, ht, rfl⟩ := hx
      have gD := dv.inv Q₀ hQ₀ g hg
      refine ⟨g * t⁻¹, mul_mem hg (inv_mem (Gal_anti (maximalReal_mono leFL) ht)), ?_⟩
      have e₃ : (g * t⁻¹) • t • Q₀ = g • Q₀ := by rw [smul_smul, inv_mul_cancel_right]
      rw [e₃]
      exact (lA _ (dv.max _ gD)).2.1 gD ns
    · exact ⟨1, one_mem _, by simpa using (lA P (dv.max _ h)).2.1 h hx⟩

end b2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace b2
open mh1
variable {l m k : ℕ} [Fact l.Prime]

lemma exists_primeRankParameters (pk : Pk m k) : ∃ m', PrimeRankParameters m m' k := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (m + k + 1)
  exact ⟨p, pk.pm, pp, pk.pk, pk.m2, pk.k2, by omega, pk.km, by omega⟩

theorem core_i (hFl : K.Fl) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility)
    (hSim : K.Sim) (hFill : H.Fill) (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hIm : H.ImUp)
    (hUn : H.Uninducing) (hL1 : L1r) (hHtw : M.Htw) (hTy : B.TypesTransfer) {ua ub : ℕ} {K F : Fld} [NumberField K] [NumberField F]
    {ι : Ql l ≃+* ℂ} {πa πb : Cusp K (Fin m)} {ra rb : Rep m (Ol l)} {D : Set (Ideal Zb)} (pk : Pk m k)
    (hu : (ua = 1 ∧ ub = m * k) ∨ (ua = m * k ∧ ub = 1)) (dg : IsDivisionPlaceSet l m K D) (kD : ∀ P ∈ D, (k : Zb) ∉ P)
    (ov : IsSplitChainField K F D) (fa : IsTypedIwahoriForm πa ua l D ∅) (fb : IsTypedIwahoriForm πb ub l D ∅) (aa : IsAttachedIntegerExponent πa ι (hf m) ra) (ab : IsAttachedIntegerExponent πb ι (hf m) rb)
    (sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)) (sb : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb)) (ei : Iso (Gal K) (red ra) (red rb))
    (imK : CyclotomicImageCondition (2 * (m * k)) K ra) (imF : CyclotomicImageCondition (2 * (m * k)) F ra) (bx : HasTypedTransfer F πb D)
    (hi : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K) :
    ∃ (L : Fld) (_ : NumberField L) (A' : Cusp L (Fin m)), FieldTower₃ F L ∧ (∀ P ∈ D, loc F P ≤ Gal L) ∧ BXa πa A' ∧
      (∀ P ∈ D, ∃ g ∈ Gal (kp F), IsSupercuspidalAt₂ A' (g • P) ∧ ∃ Y, IsPotentiallyPrincipalSeries A' (g • P) Y) ∧
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A' P := by
  have lp : l.Prime := Fact.out
  obtain ⟨dv, two, hq⟩ := id dg
  obtain ⟨fdF, leF, loF⟩ := id ov
  obtain ⟨m', pm⟩ := exists_primeRankParameters pk
  have fdK := fa.rg.fd
  have m0 : 0 < m := pk.pm.pos
  have ub0 : 0 < ub := by
    rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact mul_pos m0 pk.pk.pos
    · exact one_pos
  obtain ⟨A₀, bxa, sph₀, dsc⟩ := bx
  obtain ⟨rg₀, ap₀, ty₀⟩ := hTy m ub K F πb A₀ D (isSplitPlaceSetAwayFromEll_one dv) two ov fb.rg fb.ap (isTypedIwahoriForm_one_empty fb).ty ub0 bxa
    (fun P z _ => sph₀ P z) dsc
  have f₀ : IsTypedIwahoriForm A₀ ub l D ∅ := ⟨rg₀, ap₀, fun P h => by
    obtain ⟨e, ϑ, p, j, el, t⟩ := fb.ty P h
    exact ⟨e, ϑ, p, j, el, ty₀ P h e ϑ t⟩, fun P h h' _ => sph₀ P (fb.sph P h h' (by simp)), by simp⟩
  have a₀ : IsAttachedIntegerExponent A₀ ι (hf m) rb := ((hAt l m K ι πb (hf m) rb m0 fb.rg.conjSelfDual₂.1 ab).1 F A₀ leF).1 bxa.2.1
  obtain ⟨ima, ira, bg⟩ := imK
  obtain ⟨imaF, iraF, backgroundLetters⟩ := imF
  have e1 : Iso (Gal K ⊓ Gal (cyc l)) (red ra) (red rb) := ei.mono inf_le_left
  have eF : Iso (Gal F) (red ra) (red rb) := ei.mono (Gal_anti leF)
  have irb := ira.iso e1
  have imb := imageBigOrPrimeToEll_of_iso ei ima
  have bgb : l ∣ 2 * (m * k) → TameTaylorWilesSystems.IsBigSimpleModCentre (red rb '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) := fun h =>
    big_image_of_iso ei inf_le_left (bg h)
  have irbF : Irr (Gal F ⊓ Gal (cyc l)) (red rb) := iraF.iso (eF.mono inf_le_left)
  have imbF := imageBigOrPrimeToEll_of_iso eF imaF
  have bgbF : l ∣ 2 * (m * k) → TameTaylorWilesSystems.IsBigSimpleModCentre (red rb '' (Gal F ⊓ Gal (cyc l) : Subgroup G)) := fun h =>
    big_image_of_iso eF inf_le_left (backgroundLetters h)
  have cA := fun P hP hl => htU hHtw (u := ua) pm (hu.imp (·.1) (·.1)) dg kD fa aa sa P hP hl hi ima ira bg
  have cB := fun P hP hl => htU hHtw (u := ub) pm (hu.symm.imp (·.2) (·.2)) dg kD fb ab sb P hP hl hi imb irb bgb
  have rF : ∀ {r : Rep m (Ol l)}, IsRep (Gal K) r → IsRep (Gal F) r := fun h => h.mono (Gal_anti leF)
  have toF : ∀ {r : Rep m (Ol l)} {u : ℕ}, IsRep (Gal K) r → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.D.cris m l K P r ∧ PadicHodge.D.dR m l K P r (hodgeTateArithProgression l m u) →
      PadicHodge.D.cris m l F P r ∧ PadicHodge.D.dR m l F P r (hodgeTateArithProgression l m u) := fun {r u} rr P hP hl c => by
    have h := BreuilKisin.deformationRing_hypotheses_holds.L.res m l K F P r r ⟨inferInstance, hP, hl⟩ ⟨inferInstance, hP, hl⟩ (loc_mono leF)
      (rr.mono loc_le) ((rF rr).mono loc_le) (.refl _ _)
    exact ⟨h.1 c.1, h.2 _ c.2⟩
  obtain ⟨Xa, fXa, gXa, KXa, ka, -, -⟩ := hIm l m F ra fdF (rF aa.1)
  obtain ⟨Xb, fXb, gXb, -, kb', -, upb⟩ := hIm l m F rb fdF (rF ab.1)
  have hN : m ≤ m * (m ^ 1 * k) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos m0 1) pk.pk.pos)
  obtain ⟨e', he'⟩ : ∃ e', e' = (m * (m ^ 1 * k) - 1) / 2 - (m - 1) / 2 := ⟨_, rfl⟩
  have hE : (m - 1) / 2 + e' = (m * (m ^ 1 * k) - 1) / 2 := by omega
  obtain ⟨L, M, Mt, L₂, _, σ, θ, W, χ, T₁, tL, d2, d3, har, lD, hθ, rich, hD, hred, hb, r₁, t₁, c₁, ell, sim⟩ :=
    hsB hFl hSim hFill (e' := e') (uB := fun b => cond b ub ua) (rB := fun b => cond b rb ra)
      (X := Xa ⊔ Xb) ι pk fdF (mt1.isSplitPlaceSetAwayFromEll_of_le fdK fdF leF dv) ⟨_, two.choose_spec.1⟩
      (fun P h => by
        rw [residueCard_eq_of_split₂ leF (dv.max P h) (loF P h)]
        exact (hq P h).of_dvd (Dvd.dvd.mul_left (dvd_pow_self m (by norm_num)) 4)) kD
      (fun b => by cases b; exacts [rF aa.1, rF ab.1])
      (fun b P hP hl => by
        cases b
        · exact toF aa.1 P hP hl (cA P hP hl)
        · exact toF ab.1 P hP hl (cB P hP hl))
      (fd_sup fXa fXb) (galOver_sup₃ gXa gXb) (KXa.trans le_sup_left)
      (fun b g hg => by
        cases b
        · exact ka g (Gal_sup_le_left hg)
        · exact kb' g (Gal_sup_le_right hg))
  have fLd : FiniteDimensional ℚ L := har.fdL.1.fd
  have : NumberField L := nf L
  have leFL := le_of_fieldTower₃ tL
  have leMt := leFL.trans (harrisFields_base_le_top har)
  obtain ⟨eb, ib, -⟩ := upb _ L le_sup_right leFL d2
  obtain ⟨-, -, itM⟩ := upb _ Mt le_sup_right leMt d3
  obtain ⟨A', x, y, z⟩ := hs_L1 hBc hAt hUp hLo hG hGt hInd hShp hAdq hUn hL1 (e' := e') (θt := θ true) (θf := θ false)
    (Wt := W true) (Wf := W false) (χt := χ true) (χf := χ false) pk hu dv (mt1.isSplitPlaceSetAwayFromEll_of_le fdK fdF leF dv) two leF loF fa f₀
    aa a₀ sa (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen (irbF.mono inf_le_left))) eF hE tL har lD hθ rich hD hred (hb true).1
    (hb false).1 (hb false).2 r₁ t₁ c₁ ell sim (fun h z hz => leF.trans leFL (hi h z hz)) (ib imbF) (itM irbF)
    (fun h => eb ▸ bgbF (by simpa using h.mul_left 2))
  exact ⟨L, ‹_›, A', tL, lD, x, y, z⟩

end b2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace b2
open mh1
variable {l m k : ℕ} [Fact l.Prime]

lemma cyclotomicImageCondition_of_degree_le_two {N₁ N₂ : Fld} {r : Rep m (Ol l)} (c : ℕ) (l2 : l = 2) (om : Odd m)
    (hom : IsHom (Gal N₁ ⊓ Gal (cyc l)) (red r)) (le : N₁ ≤ N₂)
    (par : ∀ g ∈ Gal N₁, ∀ h ∈ Gal N₁, g ∉ Gal N₂ → h ∉ Gal N₂ → g * h ∈ Gal N₂)
    (ir : Irr (Gal N₁ ⊓ Gal (cyc l)) (red r)) (b : TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal N₁ ⊓ Gal (cyc l) : Subgroup G))) :
    CyclotomicImageCondition c N₂ r := by
  have sub : Gal N₂ ⊓ Gal (cyc l) ≤ Gal N₁ ⊓ Gal (cyc l) := inf_le_inf_right _ (Gal_anti le)
  have par' : ∀ g ∈ Gal N₁ ⊓ Gal (cyc l), ∀ h ∈ Gal N₁ ⊓ Gal (cyc l), g ∉ Gal N₂ ⊓ Gal (cyc l) →
      h ∉ Gal N₂ ⊓ Gal (cyc l) → g * h ∈ Gal N₂ ⊓ Gal (cyc l) := fun g hg h hh gn hn =>
    ⟨par g hg.1 h hh.1 (fun x => gn ⟨x, hg.2⟩) (fun x => hn ⟨x, hh.2⟩), mul_mem hg.2 hh.2⟩
  have bA : TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal N₂ ⊓ Gal (cyc l) : Subgroup G)) := by
    rw [big_two l2 hom sub par' b]
    exact b
  exact ⟨.inl bA, irr_two hom sub par' om ir, fun _ => bA⟩

lemma bx_baseChange_tower (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) {ub : ℕ} {K K₂ F F₂ : Fld} [NumberField K] [NumberField K₂]
    [NumberField F] [NumberField F₂] {ι : Ql l ≃+* ℂ} {πb : Cusp K (Fin m)} {πb₂ : Cusp K₂ (Fin m)}
    {rb : Rep m (Ol l)} {D : Set (Ideal Zb)} (m0 : 0 < m) (ne : D.Nonempty) (fb : IsTypedIwahoriForm πb ub l D ∅)
    (ab : IsAttachedIntegerExponent πb ι (hf m) rb) (ab₂ : IsAttachedIntegerExponent πb₂ ι (hf m) rb) (u₂ : πb₂.Unitary) (bcb : IsWeakBaseChangeOf πb πb₂) (tw : FieldTower₃ K K₂)
    (lD : ∀ P ∈ D, loc K P ≤ Gal K₂) (fdF : Fd F) (leF : K ≤ F) (le₂ : K₂ ≤ F₂) (tF : FieldTower₃ F F₂)
    (lF : ∀ P ∈ D, loc F P ≤ Gal F₂) (bx : HasTypedTransfer F πb D) : HasTypedTransfer F₂ πb₂ D := by
  obtain ⟨A₀, ⟨cs, bc, inf⟩, sp, dc⟩ := bx
  obtain ⟨P₀, h0⟩ := ne
  obtain ⟨A₂, uA, bc₂⟩ := hBc m F F₂ A₀ P₀ m0 fdF tF cs.1 (dc P₀ h0).1 (lF _ h0)
  obtain ⟨-, cs₂, inf₂, -, -, -, uP⟩ := hUp m F F₂ A₀ A₂ fdF tF cs.1 uA bc₂
  obtain ⟨-, -, infb, -, -, -, uQ⟩ := hUp m K K₂ πb πb₂ fb.rg.fd tw fb.rg.conjSelfDual₂.1 u₂ bcb
  have a₀ : IsAttachedIntegerExponent A₀ ι (hf m) rb := ((hAt l m K ι πb (hf m) rb m0 fb.rg.conjSelfDual₂.1 ab).1 F A₀ leF).1 bc
  have a₂ : IsAttachedIntegerExponent A₂ ι (hf m) rb := ((hAt l m F ι A₀ (hf m) rb m0 cs.1 a₀).1 F₂ A₂ (le_of_fieldTower₃ tF)).1 bc₂
  refine ⟨A₂, ⟨cs₂ cs, ((hAt l m K₂ ι πb₂ (hf m) rb m0 u₂ ab₂).1 F₂ A₂ le₂).2 a₂, fun φ => ?_⟩, fun P z => ?_,
    fun P h => ?_⟩
  · rw [inf₂, inf, infb]
  · refine (uP P).2.1 (sp P ?_)
    by_cases h : P ∈ D
    · exact ((uQ P).2.2.2.2.2.2.2.2 (lD P h)).1 z
    · exact fb.sph P z.1 h (by simp)
  · have x := (uP P).2.2.2.2.2.2.2.2 (lF P h)
    obtain ⟨s, Y, y⟩ := dc P h
    exact ⟨x.2.1 s, Y, (x.2.2.2.1 Y).1 y⟩

end b2

theorem B.hs (hFl : K.Fl) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility)
    (hSim : K.Sim) (hFill : H.Fill) (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hIm : H.ImUp)
    (hUn : H.Uninducing) (hL1 : L1r) (hHtw : M.Htw) (hTy : B.TypesTransfer) (hDe : B.TowerDescent₃) (hTw : B.Tw) : B.HarrisStepSingleFactor := by
  intro l m k ua ub _ K F _ _ ι πa πb ra rb D pk hu dg kD ov fa fb aa ab sa sb ei imK imF bx
  open mh1 b2 in
  have m0 : 0 < m := pk.pm.pos
  have ua0 : 0 < ua := by
    rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact one_pos
    · exact mul_pos m0 pk.pk.pos
  obtain ⟨dv, two, hq⟩ := id dg
  obtain ⟨fdF, leF, loF⟩ := id ov
  by_cases hk : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K
  · obtain ⟨L, _, A', tw, lD, x, y, z⟩ := core_i hFl hBc hAt hUp hLo hG hGt hSim hFill hInd hShp hAdq hIm hUn hL1 hHtw hTy
      pk hu dg kD ov fa fb aa ab sa sb ei imK imF bx hk
    exact hasTypedTransfer_of_tower_descent hDe hLo hG hGt m0 ua0 dv two ov fa aa sa tw lD x y z
  push Not at hk
  obtain ⟨l2, z, hz, -⟩ := hk
  have lp : l.Prime := Fact.out
  have fdK := fa.rg.fd
  have om := fa.rg.odd
  obtain ⟨-, irK, bgK⟩ := imK
  obtain ⟨-, irF, backgroundLetters⟩ := imF
  have c2 : l ∣ 2 * (m * k) := l2 ▸ Dvd.intro _ rfl
  have rF : IsRep (Gal F) ra := aa.1.mono (Gal_anti leF)
  obtain ⟨Xk, fXk, gXk, KXk, -, -, upK⟩ := hIm l m K ra fdK aa.1
  obtain ⟨Xf, fXf, gXf, FXf, -, -, upF⟩ := hIm l m F ra fdF rF
  have gX := galOver_sup₃ gXk gXf
  have gX' : GalOver (kp K) (Xk ⊔ Xf) :=
    ⟨inf_le_left.trans (KXk.trans le_sup_left), fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  have gXK : GalOver K (Xk ⊔ Xf) := ⟨KXk.trans le_sup_left, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨B₀, hB₀⟩ := dv.fin
  have hS : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, P.IsMaximal ∧ ¬ Off (insert l B₀) P := by
    rintro P (h | ⟨h, h'⟩)
    · exact ⟨dv.max P h, fun o => hB₀ P h fun p hp => o p (Finset.mem_insert_of_mem hp)⟩
    · exact ⟨h, fun o => o l (Finset.mem_insert_self _ _) lp h'⟩
  have inv : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, ∀ g ∈ Gal (kp K),
      g • P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P} := by
    rintro P (h | ⟨h, h'⟩) g hg
    · exact .inl (dv.inv P h g hg)
    · exact .inr ⟨smul_max g h, nat_mem_smul.2 h'⟩
  obtain ⟨K₁, t1, f1, -, dj1, s1⟩ := enlarge hFl fdK (fd_sup fXk fXf) gX' hS inv
  have le1 := le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := f1.1.fd
  have : NumberField K₁ := nf K₁
  have lk1 : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P h => (s1 P (.inl h)).2 ▸ loc_le
  obtain ⟨K₂, t2, f2, hi₂, lD1, le2, par⟩ := two_ext (D := D) f1 hz
    (fun P h h' => (s1 P (.inr ⟨h, l2 ▸ h'⟩)).1) dv.max (fun P h => l2 ▸ dv.ne P h)
    (fun P h => by
      rw [residueCard_eq_of_split₂ le1 (dv.max P h) (lk1 P h)]
      exact (hq P h).of_dvd (Dvd.intro _ rfl))
  have tw := t1.trans t2
  have le := le_of_fieldTower₃ tw
  have : FiniteDimensional ℚ K₂ := f2.1.fd
  have : NumberField K₂ := nf K₂
  have lD : ∀ P ∈ D, loc K P ≤ Gal K₂ := fun P h g hg => lD1 P h (by rw [(s1 P (.inl h)).2]; exact hg)
  obtain ⟨-, -, dF₁⟩ := hTw K K₁ F fdK fdF leF t1
  obtain ⟨tF, fF₂, -⟩ := hTw K K₂ F fdK fdF leF tw
  have : FiniteDimensional ℚ (K₂ ⊔ F : Fld) := fF₂.1.fd
  have : NumberField (K₂ ⊔ F : Fld) := nf _
  have dj₁ := dF₁ (Xk ⊔ Xf) (FXf.trans le_sup_right) (fd_sup fXk fXf) gXK dj1
  obtain ⟨ek, -, ik⟩ := upK _ K₁ le_sup_left le1 dj1
  obtain ⟨ef, -, iF⟩ := upF _ (K₁ ⊔ F) le_sup_right le_sup_right dj₁
  have hom : ∀ {N : Fld}, K ≤ N → IsHom (Gal N ⊓ Gal (cyc l)) (red ra) := fun h a ha b hb =>
    aa.1.1.red a (Gal_anti h ha.1) b (Gal_anti h hb.1)
  have im₂ : CyclotomicImageCondition (2 * (m * k)) K₂ ra := cyclotomicImageCondition_of_degree_le_two _ l2 om (hom le1) le2 par (ik irK) (ek ▸ bgK c2)
  have imF₂ : CyclotomicImageCondition (2 * (m * k)) (K₂ ⊔ F) ra := cyclotomicImageCondition_of_degree_le_two _ l2 om (hom (leF.trans le_sup_right)) (sup_le_sup_right le2 F)
    (fun g hg h hh gn hn => by
      obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
      obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
      exact mem_Gal_sup.2 ⟨par g g1 h h1 (fun x => gn (mem_Gal_sup.2 ⟨x, g2⟩)) (fun x => hn (mem_Gal_sup.2 ⟨x, h2⟩)),
        mul_mem g2 h2⟩) (iF irF) (ef ▸ backgroundLetters c2)
  obtain ⟨P₀, h0, -⟩ := id two
  have sc : ∀ {u : ℕ} {π : Cusp K (Fin m)}, IsTypedIwahoriForm π u l D ∅ → IsSupercuspidalAt₂ π P₀ := fun fm => by
    obtain ⟨_, _, _, _, _, t⟩ := fm.ty P₀ h0
    exact isSupercuspidalAt_of_depthZeroType hLo m0 fdK fm.rg.conjSelfDual₂.1 t
  obtain ⟨πa₂, ua₂, bca⟩ := hBc m K K₂ πa P₀ m0 fdK tw fa.rg.conjSelfDual₂.1 (sc fa) (lD _ h0)
  obtain ⟨πb₂, ub₂, bcb⟩ := hBc m K K₂ πb P₀ m0 fdK tw fb.rg.conjSelfDual₂.1 (sc fb) (lD _ h0)
  have aa₂ : IsAttachedIntegerExponent πa₂ ι (hf m) ra := ((hAt l m K ι πa (hf m) ra m0 fa.rg.conjSelfDual₂.1 aa).1 K₂ πa₂ le).1 bca
  have ab₂ : IsAttachedIntegerExponent πb₂ ι (hf m) rb := ((hAt l m K ι πb (hf m) rb m0 fb.rg.conjSelfDual₂.1 ab).1 K₂ πb₂ le).1 bcb
  have e₂ : Iso (Gal K₂) (red ra) (red rb) := ei.mono (Gal_anti le)
  have ira := im₂.2.1.mono (inf_le_left : _ ≤ Gal K₂)
  have lF₂ : ∀ P ∈ D, loc F P ≤ Gal (K₂ ⊔ F) := fun P h g hg =>
    mem_Gal_sup.2 ⟨lD P h ⟨hg.1, Gal_anti leF hg.2⟩, hg.2⟩
  have ov₂ : IsSplitChainField K₂ (K₂ ⊔ F) D := ⟨fF₂, le_sup_left, fun P h g hg =>
    mem_Gal_sup.2 ⟨hg.2, loF P h ⟨hg.1, Gal_anti le hg.2⟩⟩⟩
  obtain ⟨L, _, A', tw', lD', x, y, z'⟩ := core_i hFl hBc hAt hUp hLo hG hGt hSim hFill hInd hShp hAdq hIm hUn hL1 hHtw hTy
    pk hu (D := D) ⟨mt1.isSplitPlaceSetAwayFromEll_of_le fdK f2 le dv, two, fun P h => by rw [residueCard_eq_of_split₂ le (dv.max P h) (lD P h)]; exact hq P h⟩ kD ov₂
    (isTypedIwahoriForm_baseChange_of_split hUp fa tw ua₂ bca dv lD) (isTypedIwahoriForm_baseChange_of_split hUp fb tw ub₂ bcb dv lD) aa₂ ab₂
    (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen ira)) (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen (ira.iso e₂))) e₂ im₂ imF₂
    (bx_baseChange_tower hBc hAt hUp m0 ⟨_, h0⟩ fb ab ab₂ ub₂ bcb tw lD fdF leF le_sup_left tF lF₂ bx) fun _ => hi₂
  have leL := le.trans (le_sup_left.trans (le_of_fieldTower₃ tw'))
  have ax : IsAttachedIntegerExponent A' ι (hf m) ra := ((hAt l m K₂ ι πa₂ (hf m) ra m0 ua₂ aa₂).1 L A' (le_sup_left.trans (le_of_fieldTower₃ tw'))).1 x.2.1
  obtain ⟨-, -, inf₂, -⟩ := hUp m K K₂ πa πa₂ fdK tw fa.rg.conjSelfDual₂.1 ua₂ bca
  exact hasTypedTransfer_of_tower_descent hDe hLo hG hGt m0 ua0 dv two ov fa aa sa (tF.trans tw') (fun P h g hg => lD' P h ⟨hg.1, lF₂ P h hg⟩)
    ⟨x.1, ((hAt l m K ι πa (hf m) ra m0 fa.rg.conjSelfDual₂.1 aa).1 L A' leL).2 ax, fun φ => by rw [x.2.2, inf₂]⟩
    (fun P h => by
      obtain ⟨g, hg, r⟩ := y P h
      exact ⟨g, Gal_anti (maximalReal_mono le_sup_right) hg, r⟩) z'

end PolarisedDeformation
end
end
