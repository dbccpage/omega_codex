import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedExistence
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.CrystallineWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace AutomorphyLifting.AuxiliaryPlacesHarrisStep
open PolarisedDeformation PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}

theorem aux_ex (N : Fld) (fN : FiniteDimensional ℚ N) (le : K ≤ N) {m : ℕ} (hm : m.Prime) :
    ∃ D : Set (Ideal Zb), IsSplitPlaceSetAwayFromEll l K D ∧ D.Nonempty ∧ ∀ P ∈ D, (m : Zb) ∉ P ∧ Dec P ≤ Gal N := by
  obtain ⟨N', f', le', n⟩ := exists_normal N
  obtain ⟨Q, hQ, hB, hD⟩ := TameTaylorWilesSystems.UnitaryFormTowers.split_place N' {l, m} (by simp [hm, (Fact.out : l.Prime)])
  obtain ⟨p, hp, pQ⟩ := exists_prime_under Q
  have dec : ∀ g : G, Dec (g • Q) ≤ Gal N := fun g x hx =>
    Gal_anti le' (by simpa [mul_assoc] using n g _ (hD (dec_conj hx)))
  refine ⟨{P | Same (kp K) Q P}, ⟨?_, ?_, ?_, ⟨{p}, ?_⟩, ?_⟩, ⟨Q, Same.refl _ _⟩, ?_⟩
  · rintro _ ⟨g, -, rfl⟩; exact WeilDeligneTheory.A.max_smul hQ g
  · rintro _ ⟨g, -, rfl⟩ x hx; exact Gal_anti le (dec g hx.1)
  · exact fun P s z => hB l (by simp) (Same.nat s.symm z)
  · exact fun P s o => o p (by simp) hp (Same.nat s pQ)
  · rintro _ ⟨g, hg, rfl⟩ g' hg'; exact ⟨g' * g, mul_mem hg' hg, by rw [mul_smul]⟩
  · refine fun P s => ⟨fun z => hB m (by simp) (Same.nat s.symm z), ?_⟩
    obtain ⟨g, -, rfl⟩ := s; exact dec g

theorem step_of_harrisFields_prime {m : ℕ} (h : HarrisFields c L M M L₂ σ) (hm : m.Prime) (hc : c = m)
    (out : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal L ≤ Gal M) : Step m L M := by
  have := Fact.mk hm
  let N := (Gal M).subgroupOf (Gal L)
  have : N.Normal := ⟨fun n hn a => by
    show ((a * n * a⁻¹ : Gal L) : G) ∈ Gal M
    exact h.nor a (Gal_anti (inf_le_left : kp L ≤ L) a.2) n hn⟩
  let f : Fin c → Gal L ⧸ N := fun j => ((⟨σ j, harrisFields_rep_mem_gal₂ h j⟩ : Gal L) : Gal L ⧸ N)
  have bij : Function.Bijective f := by
    refine ⟨fun i j e => ?_, fun q => ?_⟩
    · have := QuotientGroup.eq.1 e
      exact (harrisFields_inv_mul_mem_iff h i j).1 this
    · obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨j, hj, -⟩ := h.rep x hx
      exact ⟨j, QuotientGroup.eq.2 hj⟩
  have card : Nat.card (Gal L ⧸ N) = m := by
    rw [← Nat.card_eq_of_bijective f bij, Nat.card_eq_fintype_card, Fintype.card_fin, hc]
  let φ : (Gal L ⧸ N) ≃* Multiplicative (ZMod m) := mulEquivOfPrimeCardEq card (by simp)
  refine ⟨h.fdL, h.fdM, hm, h.le, ⟨fun g => if z : g ∈ Gal L then φ ((⟨g, z⟩ : Gal L) : Gal L ⧸ N) else 1,
    fun a ha b hb => ?_, fun g hg => ?_, ?_⟩, fun P hP => .inr (out P hP)⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]
    rw [← map_mul, ← QuotientGroup.mk_mul]; rfl
  · simp only [dif_pos hg]
    rw [map_eq_one_iff _ φ.injective, QuotientGroup.eq_one_iff]; rfl
  · obtain ⟨q, hq⟩ := φ.surjective (Multiplicative.ofAdd 1)
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨x, hx, by simp only [dif_pos hx]; exact hq⟩

lemma exists_red_ind_apply_ne_zero (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) {X : Fld}
    (htr : ∀ x ∈ Gal L, ∃ y ∈ Gal Mt, y⁻¹ * x ∈ Gal X) (i j : Fin c) :
    ∃ g ∈ Gal L ⊓ Gal X, (red (ind h hθ) g).val j i ≠ 0 ∧
      ∀ j', j' ≠ j → (red (ind h hθ) g).val j' i = 0 := by
  have MtM := Gal_anti (harrisFields_inducing_le_top₂ h)
  have norL : ∀ a ∈ Gal L, ∀ x ∈ Gal Mt, a * x * a⁻¹ ∈ Gal Mt := fun a ha x hx =>
    h.nor a (Gal_anti (inf_le_left : kp L ≤ L) ha) x hx
  obtain ⟨y, hy, hyc⟩ := htr (σ j * (σ i)⁻¹) (mul_mem (harrisFields_rep_mem_gal₂ h j) (inv_mem (harrisFields_rep_mem_gal₂ h i)))
  set g := y⁻¹ * (σ j * (σ i)⁻¹)
  have gL : g ∈ Gal L := mul_mem (inv_mem (harrisFields_gal_top_le_gal_base₂ h hy)) (mul_mem (harrisFields_rep_mem_gal₂ h j) (inv_mem (harrisFields_rep_mem_gal₂ h i)))
  have e : (σ j)⁻¹ * g * σ i = (σ j)⁻¹ * y⁻¹ * (σ j)⁻¹⁻¹ := by simp only [g]; group
  have m : (σ j)⁻¹ * g * σ i ∈ Gal M := e ▸ MtM (norL _ (inv_mem (harrisFields_rep_mem_gal₂ h j)) _ (inv_mem hy))
  refine ⟨g, ⟨gL, hyc⟩, ?_, fun j' ne => ?_⟩
  · rw [red_val, ind_val h hθ gL]
    simp only [indA, Matrix.of_apply, if_pos m]
    exact res_unit _
  · rw [red_val, ind_val h hθ gL]
    simp only [indA, Matrix.of_apply]
    rw [if_neg, map_zero]
    intro z
    exact ne ((harrisFields_inv_mul_mem_iff h j' j).1 (by
      have e' : (σ j')⁻¹ * σ j = ((σ j')⁻¹ * g * σ i) * ((σ j)⁻¹ * g * σ i)⁻¹ := by group
      rw [e']; exact mul_mem z (inv_mem m)))

theorem irr_up (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) {L' X Nb : Fld}
    {σ' : Fin c → G} (h' : HarrisFields c L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ') (hθ' : IsHom (Gal (M ⊔ L')) θ)
    (hσ : ∀ j, σ' j ∈ Gal L' ∧ (σ' j)⁻¹ * σ j ∈ Gal Mt) {P : Ideal Zb} (hlP : (l : Zb) ∉ P)
    (hw : Wild L M Mt L₂ σ θ P) (pX : Ine P ≤ Gal X)
    (nb : ∀ x ∈ Gal Nb, x ∈ Gal Mt ∧ ∀ g ∈ Gal (kp L), ru l (θ (g⁻¹ * x * g)) = 1)
    (dj : LinearlyDisjointFromGalois L L' (X ⊔ Nb)) (htr : ∀ x ∈ Gal L', ∃ y ∈ Gal (Mt ⊔ L'), y⁻¹ * x ∈ Gal X) :
    Irr (Gal L' ⊓ Gal X) (red (ind h' hθ')) := by
  have MM := Gal_anti (harrisFields_inducing_le_top₂ h)
  have σk : ∀ j, σ j ∈ Gal (kp L) := fun j => Gal_anti (inf_le_left : kp L ≤ L) (harrisFields_rep_mem_gal₂ h j)
  have cj : ∀ j, ∀ x ∈ Gal Mt, (σ j)⁻¹ * x * σ j ∈ Gal M := fun j x hx =>
    MM (by simpa using h.nor _ (inv_mem (σk j)) x hx)
  refine irr_sep (Gal (Mt ⊔ L') ⊓ Gal X : Subgroup G) (fun x hx => ⟨Gal_sup_le_right hx.1, hx.2⟩)
    (fun x hx i j ij => ?_) (fun i j ij => ?_) (exists_red_ind_apply_ne_zero h' hθ' htr)
  · rw [red_val, ind_diag_val h' hθ' hx.1, if_neg ij, map_zero]
  · obtain ⟨x, hx, ne⟩ := ind_sep h hθ hlP hw i j ij
    obtain ⟨y, hy, u⟩ := dj x (harrisFields_gal_top_le_gal_base₂ h hx.2)
    obtain ⟨u1, u2⟩ := nb _ (Gal_sup_le_right u)
    have yM : y ∈ Gal Mt := by simpa using mul_mem (Subgroup.mem_inf.1 hx).2 (inv_mem u1)
    have yX : y ∈ Gal X := by simpa using mul_mem (pX hx.1) (inv_mem (Gal_sup_le_left u))
    have y' : y ∈ Gal (Mt ⊔ L') := mem_Gal_sup.2 ⟨yM, hy⟩
    have key : ∀ a, (red (ind h' hθ') y).val a a = (red (ind h hθ) x).val a a := fun a => by
      rw [red_val, red_val, ind_diag_val h' hθ' y', ind_diag_val h hθ hx.2, if_pos rfl, if_pos rfl,
        show (σ' a)⁻¹ * y * σ' a = ((σ' a)⁻¹ * σ a) * ((σ a)⁻¹ * y * σ a) * ((σ' a)⁻¹ * σ a)⁻¹ by group,
        θ_conj h hθ (MM (hσ a).2) (cj a y yM),
        show (σ a)⁻¹ * x * σ a = ((σ a)⁻¹ * y * σ a) * ((σ a)⁻¹ * (y⁻¹ * x) * σ a) by group,
        hθ _ (cj a y yM) _ (cj a _ u1), Units.val_mul, map_mul]
      have : IsLocalRing.residue (Ol l) (θ ((σ a)⁻¹ * (y⁻¹ * x) * σ a) : Ol l) = 1 :=
        congrArg Units.val (u2 _ (σk a))
      rw [this, mul_one]
    exact ⟨y, ⟨y', yX⟩, by rw [key, key]; exact ne⟩

theorem dat_sup_empty {L' : Fld} {σ' : Fin c → G} (h' : HarrisFields c L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ') (le : L ≤ L')
    (hσ : ∀ j, σ' j ∈ Gal L' ∧ (σ' j)⁻¹ * σ j ∈ Gal Mt) {D : Set (Ideal Zb)} (sD : ∀ P ∈ D, loc L' P ≤ Gal Mt)
    {e : ℕ} {T : Finset (Ideal Zb)} {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ} {θ : G → (Ol l)ˣ}
    (hT : ∀ t ∈ T, t.IsMaximal ∧ (l : Zb) ∈ t) (d : Dat e K T ψ D L M Mt L₂ σ θ) :
    Dat e K T ψ ∅ L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ' θ := by
  have h := d.har
  have MM := Gal_anti (harrisFields_inducing_le_top₂ h)
  refine ⟨h', d.le.trans le, fun P hP hl g hg => mem_Gal_sup.2 ⟨d.ell P hP hl (hu.loc_anti le P hg), hg.2⟩,
    fun P hP _ g hg => mem_Gal_sup.2 ⟨?_, hg.2⟩,
    hu.isRep_mono Gal_sup_le_left d.rep, fun s hs sn g hg => d.pol s (Gal_anti (hu.totally_real_subfield_mono le_sup_left) hs)
      (fun z => sn (hu.cm_key h.fdM h'.fdM le_sup_left ⟨hs, z⟩)) g (Gal_sup_le_left hg),
    fun P hP => hP.elim, fun t ht s hs => ?_⟩
  · by_cases n : P ∈ D
    · exact sD P n (mem_local_of_mem_inertia₂ hg.1 hg.2)
    · exact d.out P hP n ⟨hg.1, Gal_anti le hg.2⟩
  · obtain ⟨π, hπ⟩ := d.lT t ht s hs
    refine ⟨π, fun j g hg => ?_⟩
    have gM := d.ell _ (WeilDeligneTheory.A.max_smul (hT t ht).1 s) (Same.nat ⟨s, hs, rfl⟩ (hT t ht).2)
      (mem_local_of_mem_inertia₂ hg.1 (Gal_anti le hg.2))
    rw [← hπ j g ⟨hg.1, Gal_anti le hg.2⟩, show (σ' j)⁻¹ * g * σ' j =
      ((σ' j)⁻¹ * σ j) * ((σ j)⁻¹ * g * σ j) * ((σ' j)⁻¹ * σ j)⁻¹ by group,
      θ_conj h (c1_hom d.rep) (MM (hσ j).2) (harrisFields_conj_mem_inertia h j hg.1 gM).2]

end AutomorphyLifting.AuxiliaryPlacesHarrisStep
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace AutomorphyLifting.AuxiliaryPlacesHarrisStep
open PolarisedDeformation PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}

theorem kill0 (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) (ι : Ql l ≃+* ℂ) (b₀ : Bool) {e : ℕ} {T : Finset (Ideal Zb)}
    {ψ : Bool → Ideal Zb → Fin c → G → (Ol l)ˣ} {v : Bool → Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ}
    {w : Bool → Fin c → ℤ} {D : Set (Ideal Zb)} {θ : Bool → G → (Ol l)ˣ}
    (I : ∀ b, WeightDataAtEll₂ e K T (ψ b) (v b) (w b)) (d : ∀ b, Dat e K T (ψ b) D L M Mt L₂ σ (θ b))
    (hD : IsSplitPlaceSetAwayFromEll l K D) (rq : ∀ g, ru l (θ false g) = ru l (θ true g))
    {X : Fld} (fX : FiniteDimensional ℚ X) (gX : GalOver (kp L) X) :
    ∃ L' Nb, FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') X ∧ LinearlyDisjointFromGalois L L' (X ⊔ Nb) ∧
      (∀ b, ∀ x ∈ Gal Nb, x ∈ Gal Mt ∧ ∀ g ∈ Gal (kp L), ru l (θ b (g⁻¹ * x * g)) = 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → b₀ = false → loc L P ≤ Gal L') ∧
      (∀ P ∈ D, loc L' P ≤ Gal Mt) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → b₀ = true → loc L' P ≤ Gal Nb) ∧
      ∀ b, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal (M ⊔ L'), θ b g = 1 := by
  have h := (d true).har
  have fL := h.fdL.1.fd
  have fM := h.fdM.1.fd
  have fMt := (hu.harrisFields_isUnramifiedCMField h).1.fd
  have r := fun b => ram_ex hLo (I b) (d b) ι
  choose B hB using fun b => (r b).1
  obtain ⟨BD, hBD⟩ := hD.fin
  let B' := B true ∪ B false ∪ BD ∪ {l}
  choose N₁ f1 n1 using fun b => exists_normal_field_killing_ramification fM (c1_hom (d b).rep) B' (r b).2
  have := f1 true
  have := f1 false
  obtain ⟨Ns, fs, ls, ns⟩ := exists_normal (N₁ true ⊔ N₁ false ⊔ Mt)
  have ls' : ∀ b, N₁ b ≤ Ns := fun b => by
    cases b
    exacts [(le_sup_right.trans le_sup_left).trans ls, (le_sup_left.trans le_sup_left).trans ls]
  obtain ⟨Nb, fb, nb⟩ := nbar_ex h (d true).rep
  have nbn : ∀ g ∈ Gal (kp L), ∀ x ∈ Gal Nb, g * x * g⁻¹ ∈ Gal Nb := fun g hg x hx =>
    (nb _).2 ⟨h.nor g hg x ((nb x).1 hx).1, fun g' hg' => by
      simpa [mul_assoc] using ((nb x).1 hx).2 _ (mul_mem (inv_mem hg) hg')⟩
  let N : Ideal Zb → Fld := fun P => if (l : Zb) ∈ P then (if b₀ = true then Nb else L) else Ns
  obtain ⟨L', a1, a2, a3, a4, a5⟩ := exists_disjoint_field_with_local_groups hFl h.fdL (X := X ⊔ Nb) inferInstance
    ⟨gX.1.trans le_sup_left, fun g hg x hx => mem_Gal_sup.2
      ⟨gX.2 g hg x (Gal_sup_le_left hx), nbn g hg x (Gal_sup_le_right hx)⟩⟩ B' N
    (fun P => by
      have : N P = L ∨ N P = Nb ∨ N P = Ns := by simp only [N]; split_ifs <;> simp
      rcases this with q | q | q <;> rw [q] <;> assumption)
    (fun P g hg x => by
      simp only [N]; split_ifs
      exacts [nbn g hg x, conj_mem_gal_of_cm₃ h.fdL.1 hg, ns g x])
    (fun P g hg => by
      have : (l : Zb) ∈ g • P ↔ (l : Zb) ∈ P :=
        ⟨Same.nat (Same.symm ⟨g, hg, rfl⟩), Same.nat ⟨g, hg, rfl⟩⟩
      simp only [N, this])
  have oD : ∀ P ∈ D, ¬ Off B' P := fun P hP o => hBD P hP fun p q => o p (by simp [B', q])
  have ol : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B' P := fun P hP o => o l (by simp [B']) Fact.out hP
  refine ⟨L', Nb, a1, a2, disj_mono a3 le_sup_left, a4, fun b x hx => ⟨((nb x).1 hx).1, fun g hg => ?_⟩,
    fun P p1 p2 p3 x hx => ?_, fun P hP x hx => ?_, fun P p1 p2 p3 x hx => ?_, fun b P hP nl x hx => ?_⟩
  · have := ((nb x).1 hx).2 g hg
    cases b
    · rw [rq, this]
    · exact this
  · refine ((a5 P p1 (ol P p2) x).2 ⟨hx, ?_⟩).2
    have : N P = L := by simp [N, p2, p3]
    rw [this]; exact hx.2
  · have := ((a5 P (hD.max P hP) (oD P hP) x).1 hx).2
    simp only [N, if_neg (hD.ne P hP)] at this
    exact Gal_anti (le_sup_right.trans ls) this
  · have : N P = Nb := by simp [N, p2, p3]
    rw [← this]; exact ((a5 P p1 (ol P p2) x).1 hx).2
  · have xM : x ∈ Ine P ⊓ Gal M := ⟨hx.1, Gal_sup_le_left hx.2⟩
    by_cases o : Off B' P
    · exact hB b P hP (fun p q => o p (by cases b <;> simp [B', q])) x xM
    · have := ((a5 P hP o x).1 (mem_local_of_mem_inertia₂ hx.1 (Gal_sup_le_right hx.2))).2
      simp only [N, if_neg nl] at this
      exact n1 b Ns (ls' b) ns P hP nl o x xM this

lemma fil_cast [NumberField M] {L₃ : Fld} (q : L₂ = L₃) {ι e w D θ} {W : Rep c (Ol l)} {χ}
    (f : Fil L M Mt L₂ σ ι e w D θ W χ) : Fil L M Mt L₃ σ ι e w D θ W χ := q ▸ f

lemma harrisFields_congr {L₃ : Fld} (q : L₂ = L₃) (f : HarrisFields c L M Mt L₂ σ) : HarrisFields c L M Mt L₃ σ := q ▸ f

end AutomorphyLifting.AuxiliaryPlacesHarrisStep
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace AutomorphyLifting
open PolarisedDeformation PolarisedDeformation.hf AuxiliaryPlacesHarrisStep

theorem T.harrisInducedUnramifiedExists_of_lo_fl (hLo : PolarisedDeformation.K.Lo) (hFl : PolarisedDeformation.K.Fl) : AutomorphyLifting.T.HarrisInducedUnramifiedExists := by
  intro l m e _ b₀ K X ι T w v ψ hm m2 lm hK fX gX rT cov sT sym wt hψ
  have fc := fd_cyc (n := m) hm.pos
  have fK := hK.1.fd
  have nK := hu.nf hK
  have nd : ¬ l ∣ m ^ 1 * 1 := fun q =>
    lm ((Nat.prime_dvd_prime_iff_eq Fact.out hm).1 (by simpa using q))
  obtain ⟨D, hD, nD, aD⟩ := aux_ex (l := l) (K ⊔ X ⊔ cyc m) inferInstance (le_sup_left.trans le_sup_left) hm
  have hq : ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD m] := fun P hP =>
    mk2.qq_modEq_one_of_loc_le_gal_cyc (hD.max P hP) (aD P hP).1 fun g hg => Gal_sup_le_right ((aD P hP).2 hg.1)
  have kD : ∀ P ∈ D, ((1 : ℕ) : Zb) ∉ P := fun P hP z =>
    (hD.max P hP).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using z))
  have h0 : IsSplitPlaceSetAwayFromEll l K ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨L, M, Mt, L₂, σ, tw, d1, d2, d3, h, spl, -, -, -, ns, ell, out, hc1, -⟩ :=
    auxiliaryFieldsExist_of_fields hFl l m 1 1 K X D ∅ hm m2 (.inl rfl) odd_one hm.one_lt.ne (by omega) (fun _ => rfl) hK fX gX
      hD hq kD nD h0 (by simp)
  obtain ⟨rfl, rfl⟩ := hc1 nd
  have le := hu.le_of_fieldTower₂ tw
  have I : ∀ b, WeightDataAtEll₂ e K T (ψ b) (v b) (w b) := fun b =>
    ⟨hK, cov, fun t ht j => ⟨(hψ b t ht j).1, (hψ b t ht j).2.1, (hψ b t ht j).2.2.1⟩, wt b, sym b⟩
  obtain ⟨θ, d, -, -, rq⟩ := theta_ex e h hK le hD h0 (by simp) rT cov sT hψ ell out ns fun P hP =>
    cop_ex hm (.inl rfl) fK (hD.max P hP) (hq P hP) (kD P hP)
  have fMt := (hu.harrisFields_isUnramifiedCMField h).1.fd
  have gK : Gal (kp L₂) ≤ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono le)
  obtain ⟨L', Nb, tw', fd', e1, e2, nb, k1, k2, k3, k4⟩ := kill0 hFl hLo ι b₀ I d hD rq
    (X := X ⊔ Mt) inferInstance ⟨(inf_le_left.trans h.le).trans le_sup_right, fun g hg x hx =>
      mem_Gal_sup.2 ⟨gX.2 g (gK hg) x (Gal_sup_le_left hx), h.nor g hg x (Gal_sup_le_right hx)⟩⟩
  have le' := hu.le_of_fieldTower₂ tw'
  have e3 := disj_mono e2 le_sup_left
  obtain ⟨σ', h', hσ⟩ := exists_harrisFields_sup h fd' le' (disj_mono e3 le_sup_right)
  have lT : ∀ t ∈ T, t.IsMaximal ∧ (l : Zb) ∈ t := fun t ht =>
    ⟨rT.1 t ht, (cov t (rT.1 t ht)).2 fun o => o t ht (Same.refl _ _)⟩
  have d' := fun b => dat_sup_empty h' le' hσ k2 lT (d b)
  have nM := hu.nf h'.fdM
  choose χ hχ using fun b => fil_of hLo (I b) (d' b) h0 ι fun P hP _ => k4 b P hP
  have dM : LinearlyDisjointFromGalois K (Mt ⊔ L') X := fun g hg => by
    obtain ⟨x, hx, m1⟩ := d3 g hg
    obtain ⟨y, hy, m2⟩ := e3 x (harrisFields_gal_top_le_gal_base₂ h hx)
    refine ⟨y, mem_Gal_sup.2 ⟨by simpa using mul_mem hx (inv_mem (Gal_sup_le_right m2)), hy⟩, ?_⟩
    simpa [mul_assoc] using mul_mem (Gal_sup_le_left m2) m1
  have E : L₂ ⊔ L' = L' := sup_eq_right.2 le'
  refine ⟨L', Mt ⊔ L', nM, σ', θ, fun b => ind (d' b).har (c1_hom (d' b).rep), χ,
    tw.trans tw', disj_trans d1 (disj_mono e1 le_sup_left), disj_trans d2 (disj_mono e3 le_sup_left), dM,
    harrisFields_congr E h', step_of_harrisFields_prime h' hm (by simp) fun P hP => (d' true).out P hP (by simp),
    fun hb P hP hl g hg => k1 P hP hl hb ⟨hg.1, spl P (.inr ⟨hP, hl⟩) hg⟩,
    fun hb P hP hl b g hg => red_one _ _ ((d' true).ell P hP hl hg) fun j =>
      (nb b g (k3 P hP hl hb hg)).2 _ (Gal_anti (inf_le_left.trans le') (hσ j).1),
    fun g hg => red_eq _ _ _ rq hg, fun b => ⟨fil_cast E (hχ b), ?_,
      ⟨(residualInducedHom₂ (d' b).har (c1_hom (d' b).rep)).range, residualInducedHom_range_finite _ _ (c1_cont (d' b).rep),
        not_dvd_card_residualInducedHom_range _ _ (c1_cont (d' b).rep) rfl nd, fun g hg => ⟨⟨g, hg⟩, rfl⟩⟩, fun P hP s hs => ?_⟩⟩
  · obtain ⟨P, hP⟩ := nD
    exact irr_up h (c1_hom (d b).rep) _ _ hσ (hD.ne P hP) ((d b).wild P hP)
      (fun x hx => Gal_sup_le_right (Gal_sup_le_left ((aD P hP).2 (Ine_le_Dec P hx)))) (nb b)
      (disj_mono e2 (sup_le_sup_right le_sup_left _)) fun x hx => dM x (Gal_anti (le.trans le') hx)
  · obtain ⟨π, hπ⟩ := (d' b).lT P hP s hs
    exact ⟨fun j x => θ b ((σ' j)⁻¹ * x * σ' j), π, fun g hg => ind_diag _ _ ((d' b).ell _
      (WeilDeligneTheory.A.max_smul (lT P hP).1 s) (Same.nat ⟨s, hs, rfl⟩ (lT P hP).2) hg), hπ⟩

end AutomorphyLifting
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace AutomorphyLifting

section
open PolarisedDeformation PolarisedDeformation.hf AuxiliaryPlacesHarrisStep

theorem T.harrisInducedUnramifiedOddRank_of_abelianExtension (hLo : PolarisedDeformation.K.Lo) (hFl : PolarisedDeformation.K.Fl) (hF : AutomorphyLifting.T.AbelianExtensionOddDegreeExists) : AutomorphyLifting.T.HarrisInducedUnramifiedOddRank := by
  intro l c e _ b₀ K X ι T w v ψ oc lc hK fX gX rT cov sT sym wt hψ
  have fK := hK.1.fd
  have nK := hu.nf hK
  obtain ⟨D, M, σ, hD, nD, aD, d3, h, ell, out⟩ := hF l c K X oc hK fX gX
  have h0 : IsSplitPlaceSetAwayFromEll l K ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  have ns : ∀ P ∈ D, IsNonsplitIn K M K σ P := fun P hP => ⟨inf_le_right, fun j => by
    obtain ⟨g, hg, hm⟩ := (aD P hP).2.2 j
    exact ⟨g, mem_local_of_mem_inertia₂ hg (Gal_sup_le_left ((aD P hP).2.1 (Ine_le_Dec P hg))), hm⟩⟩
  have hp : ∀ P ∈ D, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧ p.Coprime c := fun P hP => by
    have := hD.max P hP
    obtain ⟨p, pp, pP⟩ := exists_prime_under P
    refine ⟨p, pp, pP, (Nat.Prime.coprime_iff_not_dvd pp).2 fun q => (aD P hP).1 ?_⟩
    obtain ⟨k, rfl⟩ := q
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ pP
  have I : ∀ b, WeightDataAtEll₂ e K T (ψ b) (v b) (w b) := fun b =>
    ⟨hK, cov, fun t ht j => ⟨(hψ b t ht j).1, (hψ b t ht j).2.1, (hψ b t ht j).2.2.1⟩, wt b, sym b⟩
  obtain ⟨θ, d, -, -, rq⟩ := theta_ex e h hK le_rfl hD h0 (by simp) rT cov sT hψ ell out ns hp
  have fMt := (hu.harrisFields_isUnramifiedCMField h).1.fd
  obtain ⟨L', Nb, tw', fd', e1, e2, nb, k1, k2, k3, k4⟩ := kill0 hFl hLo ι b₀ I d hD rq
    (X := X ⊔ M) inferInstance ⟨(inf_le_left.trans h.le).trans le_sup_right, fun g hg x hx =>
      mem_Gal_sup.2 ⟨gX.2 g hg x (Gal_sup_le_left hx), h.nor g hg x (Gal_sup_le_right hx)⟩⟩
  have le' := hu.le_of_fieldTower₂ tw'
  have e3 := disj_mono e2 le_sup_left
  obtain ⟨σ', h', hσ⟩ := exists_harrisFields_sup h fd' le' (disj_mono e3 le_sup_right)
  have lT : ∀ t ∈ T, t.IsMaximal ∧ (l : Zb) ∈ t := fun t ht =>
    ⟨rT.1 t ht, (cov t (rT.1 t ht)).2 fun o => o t ht (Same.refl _ _)⟩
  have d' := fun b => dat_sup_empty h' le' hσ k2 lT (d b)
  have nM := hu.nf h'.fdM
  choose χ hχ using fun b => fil_of hLo (I b) (d' b) h0 ι fun P hP _ => k4 b P hP
  have dM : LinearlyDisjointFromGalois K (M ⊔ L') X := fun g hg => by
    obtain ⟨x, hx, m1⟩ := d3 g hg
    obtain ⟨y, hy, m2⟩ := e3 x (harrisFields_gal_top_le_gal_base₂ h hx)
    refine ⟨y, mem_Gal_sup.2 ⟨by simpa using mul_mem hx (inv_mem (Gal_sup_le_right m2)), hy⟩, ?_⟩
    simpa [mul_assoc] using mul_mem (Gal_sup_le_left m2) m1
  have E : K ⊔ L' = L' := sup_eq_right.2 le'
  refine ⟨L', M ⊔ L', nM, σ', θ, fun b => ind (d' b).har (c1_hom (d' b).rep), χ,
    tw', disj_mono e1 le_sup_left, disj_mono e3 le_sup_left, dM,
    harrisFields_congr E h',
    fun hb P hP hl => k1 P hP hl hb,
    fun hb P hP hl b g hg => red_one _ _ ((d' true).ell P hP hl hg) fun j =>
      (nb b g (k3 P hP hl hb hg)).2 _ (Gal_anti (inf_le_left.trans le') (hσ j).1),
    fun g hg => red_eq _ _ _ rq hg, fun b => ⟨fil_cast E (hχ b), ?_,
      ⟨(residualInducedHom₂ (d' b).har (c1_hom (d' b).rep)).range, residualInducedHom_range_finite _ _ (c1_cont (d' b).rep),
        not_dvd_card_residualInducedHom_range _ _ (c1_cont (d' b).rep) rfl lc, fun g hg => ⟨⟨g, hg⟩, rfl⟩⟩, fun P hP s hs => ?_⟩⟩
  · obtain ⟨P, hP⟩ := nD
    exact irr_up h (c1_hom (d b).rep) _ _ hσ (hD.ne P hP) ((d b).wild P hP)
      (fun x hx => Gal_sup_le_right ((aD P hP).2.1 (Ine_le_Dec P hx))) (nb b)
      (disj_mono e2 (sup_le_sup_right le_sup_left _)) fun x hx => dM x (Gal_anti le' hx)
  · obtain ⟨π, hπ⟩ := (d' b).lT P hP s hs
    exact ⟨fun j x => θ b ((σ' j)⁻¹ * x * σ' j), π, fun g hg => ind_diag _ _ ((d' b).ell _
      (WeilDeligneTheory.A.max_smul (lT P hP).1 s) (Same.nat ⟨s, hs, rfl⟩ (lT P hP).2) hg), hπ⟩

end

namespace T
open PolarisedDeformation PolarisedDeformation.b2 PolarisedDeformation.mh1

theorem harrisInducedPairOddRank_of_adequateTensorInduced (hFl : PolarisedDeformation.K.Fl) (hSim : PolarisedDeformation.K.Sim) (hF : AutomorphyLifting.T.HarrisInducedUnramifiedOddRank) (hA : AutomorphyLifting.T.AdequateTensorInduced) (hIm : PolarisedDeformation.H.ImUp) :
    AutomorphyLifting.T.HarrisInducedPairOddRank := by
  intro l m u e' _ uB K ι rB om ou lm fdK rr cb bg
  have lp : l.Prime := Fact.out
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have : NumberField K := nf K
  choose Xf fXf gXf KXf kf cf up using fun b => hIm l m K (rB b) fdK (rr b)
  obtain ⟨X, hX⟩ : ∃ X, X = Xf false ⊔ Xf true := ⟨_, rfl⟩
  have fX : FiniteDimensional ℚ X := hX ▸ fd_sup (fXf false) (fXf true)
  have gX : GalOver ⊥ X := hX ▸ galOver_sup₃ (gXf false) (gXf true)
  have hle : ∀ b, Xf b ≤ X := fun b => by
    cases b
    · exact hX ▸ le_sup_left
    · exact hX ▸ le_sup_right
  have KX : K ≤ X := (KXf false).trans (hle false)
  have kill : ∀ b, ∀ g ∈ Gal X, red (rB b) g = 1 := fun b g hg => kf b g (Gal_anti (hle b) hg)
  have cX : cyc l ≤ X := (cf false).trans (hle false)
  choose N fN _ leN pN using fun b => exists_connects_crystalline_diagonal hFl fK (rr b) fun P h h' => (cb b P h h').1
  obtain ⟨N₀, f0, l0, n0, -⟩ := exists_normal' (fd_sup (fd_sup (fN false) (fN true)) fX)
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  have dv : IsSplitPlaceSetAwayFromEll l K (∅ : Set (Ideal Zb)) := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨K₁, t1, f1, dj1, -, sL⟩ := enlarge2 hFl fdK fX gX' f0 n0 dv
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
  obtain ⟨Bz, hBz⟩ : ∃ Bz : Fin u → ℤ, ∀ k, Bz k = ((e' : ℤ) - hf m) + ((k : ℕ) - hf u) := ⟨_, fun _ => rfl⟩
  have sim0 : ∀ Q ∈ T, ∀ b : ℤ, IsRep (loc K₁ Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K₁ Q (c1 (θe b)) (fun _ => {b}) := fun Q h b => by
    have rq : IsRep (loc K₁ Q) (rB true) := (rr true).mono (loc_le.trans (Gal_anti le1))
    exact (hSim l m m K₁ Q _ _ ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ rq rq).2.2.2.2.2.1 b (θe b) (hθ b)
  obtain ⟨L, M, _, σ, θ, W, χ, tL, -, dj2, dj3, har, -, hW1, hred, hb⟩ :=
    hF l (m * u) e' true K₁ (X ⊔ K₁) ι T (fun b => centredProductWeight m u (uB b) e')
      (fun b Q j τ => a b Q (finProdFinEquiv.symm j).1 τ + Bz (finProdFinEquiv.symm j).2)
      (fun b Q j g => x b Q (finProdFinEquiv.symm j).1 g * θe (Bz (finProdFinEquiv.symm j).2) g) (om.mul ou) lm f1 (fd_sup fX inferInstance)
      (galOver_sup f1.1 rfl gX (inf_le_left.trans le_sup_right))
      rT hout (fun Q h => (sL Q (tT Q h).1 (tT Q h).2).1) (fun b => GaloisWeightFunction.map_sub_centredProductWeight_eq om ou)
      (fun b Q h τ hτ => by
        simp only [hBz]
        exact GaloisWeightFunction.map_add_eq_map_centredProductWeight ((hx b Q (tT Q h)).2.2.2.2.2 τ hτ))
      (fun b Q h j => by
        obtain ⟨-, -, -, rd, ci, -⟩ := hx b Q (tT Q h)
        obtain ⟨-, -, -, rd', -, -⟩ := hx true Q (tT Q h)
        obtain ⟨c1, c2, c3⟩ := ci (finProdFinEquiv.symm j).1
        obtain ⟨d1, d2, d3⟩ := sim0 Q h (Bz (finProdFinEquiv.symm j).2)
        obtain ⟨e1, e2, e3⟩ := c1_mul hSim ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ c1 d1 c2 d2 c3 d3
        refine ⟨e1, e2, e3, fun g hg => ?_⟩
        have hg' : g ∈ loc K₁ Q := ⟨Ine_le_Dec Q hg.1, hg.2⟩
        rw [red_c1_mul (red_char (rd g hg') _), red_c1_mul (red_char (rd' g hg') _)])
  have fLd : FiniteDimensional ℚ L := har.fdL.1.fd
  have le2 := le_of_fieldTower₃ tL
  have leL := le1.trans le2
  have leM : K ≤ M := leL.trans har.le
  have djL : LinearlyDisjointFromGalois K L X := disj_trans dj1 (disj_mono dj2 le_sup_left)
  have djM : LinearlyDisjointFromGalois K M X := disj_trans dj1 (disj_mono dj3 le_sup_left)
  obtain ⟨T₁, r₁, t₁, c₁⟩ := reps_of hFl har.fdL.1.tr.1
    (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2.1⟩
  refine ⟨L, M, ‹_›, σ, θ, W, χ, T₁, t1.trans tL, har, hred,
    fun b => ⟨(hb b).1, TensorBigImage.irr_mono inf_le_left ((up b X M (hle b) leM djM).2.2 (bg b).1), fun b' => ?_⟩,
    r₁, fun P h => (t₁ P h).2.1, ?_, fun P h h' => spl_mono f1.1 har.fdL.1 le2 (sL P h h').1, ?_⟩
  · obtain ⟨e, -, i⟩ := up b X L (hle b) leL djL
    exact TensorBigImage.big_reduction_tensor hA om.pos (om.mul ou).pos fK (rr b) (hb b').1.rep leL
      (cX.trans le_sup_left) (fun g hg => kill b g (Gal_anti le_sup_left hg)) (bg b) e (i (bg b).1)
      (hb b').2.1 (hb b').2.2.1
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
    obtain ⟨α, π₁, d1, e1⟩ := (hb true).2.2.2 Q hQ s hs
    obtain ⟨α', π₂, d2, e2⟩ := (hb false).2.2.2 Q hQ s hs
    obtain ⟨r0, c0, s0, rd0, -, -⟩ := hx false Q ⟨mQ₀, lQ₀⟩
    obtain ⟨r1, c1, s1, rd1, -, -⟩ := hx true Q ⟨mQ₀, lQ₀⟩
    obtain ⟨sa, ca, ra'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr false) r0 c0 s0 rd0
    obtain ⟨sb, -, rb'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr true) r1 c1 s1 rd1
    have iL : ∀ {n : ℕ} {ρ : Rep n (Ol l)}, IsRep (Gal K) ρ → IsRep (loc L (s • Q)) ρ := fun h =>
      h.mono (loc_le.trans (Gal_anti leL))
    refine sim_at1 hSim ⟨fLd, mQ, lQ⟩ (iL (rr false)) (iL (rr true)) ((hb true).1.rep.mono loc_le)
      ((hb false).1.rep.mono loc_le) sa sb ca ((hb true).1.ell _ mQ lQ).2.1 ((hb false).1.ell _ mQ lQ).2.1
      d1 d2 (hW1 rfl _ mQ lQ true) (hW1 rfl _ mQ lQ false) ra' rb' (phi finProdFinEquiv.symm π₁ π₂) fun u g hg => ?_
    rw [e1 _ g hg, e2 _ g hg]
    simp only [phi_fst, phi_snd]
    exact mul_left_comm _ _ _

end T
end AutomorphyLifting

end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
namespace CMTypeCharacterWeights₃
open PolarisedDeformation.mh1
variable {l m : ℕ} [Fact l.Prime]

theorem chars (hSim : PolarisedDeformation.K.Sim) {K K₁ N : Fld} {Q : Ideal Zb} {r : Rep m (Ol l)} {H : (Qb →+* Ql l) → Multiset ℤ}
    (le1 : K ≤ K₁) (fK : FiniteDimensional ℚ K) (f1 : FiniteDimensional ℚ K₁) (fN : FiniteDimensional ℚ N)
    (hQ : Q.IsMaximal) (hl : (l : Zb) ∈ Q)
    (ch : ∃ χ : Fin m → G → (Ol l)ˣ, IsRep (loc N Q) (TensorProductLifting.dg χ) ∧ PadicHodge.D.cris m l N Q (TensorProductLifting.dg χ) ∧
      simB PadicHodge.D m l N Q r (TensorProductLifting.dg χ)) (sub : loc K₁ Q ≤ Gal N) (rr : IsRep (Gal K) r)
    (dH : PadicHodge.D.dR m l K Q r H) (kill : ∀ g ∈ loc K₁ Q, red r g = 1) :
    ∃ (χ : Fin m → G → (Ol l)ˣ) (a : Fin m → (Qb →+* Ql l) → ℤ), IsRep (loc K₁ Q) (TensorProductLifting.dg χ) ∧
      PadicHodge.D.cris m l K₁ Q (TensorProductLifting.dg χ) ∧ simB PadicHodge.D m l K₁ Q r (TensorProductLifting.dg χ) ∧
      (∀ g ∈ loc K₁ Q, red (TensorProductLifting.dg χ) g = 1) ∧
      (∀ i, IsRep (loc K₁ Q) (c1 (χ i)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (χ i)) ∧
        PadicHodge.D.dR 1 l K₁ Q (c1 (χ i)) fun τ => {a i τ}) ∧
      ∀ τ, Induces τ Q → (Finset.univ.val.map fun i => a i τ) = H τ := by
  obtain ⟨χ, x, y, z⟩ := ch
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  have Lw := Kt.L
  have t1 : LocalLiftingRing.At l K₁ Q := ⟨f1, hQ, hl⟩
  have tN : LocalLiftingRing.At l N Q := ⟨fN, hQ, hl⟩
  have tK : LocalLiftingRing.At l K Q := ⟨fK, hQ, hl⟩
  have lo : loc K₁ Q ≤ loc N Q := fun g hg => ⟨hg.1, sub hg⟩
  have r1 := x.mono lo
  have c1' := (Lw.res m l N K₁ Q _ _ tN t1 lo x r1 (.refl _ _)).1 y
  have s1 : simB PadicHodge.D m l K₁ Q r (TensorProductLifting.dg χ) := Kt.res f1 lo (.refl _ _) (.refl _ _) z
  have rK : IsRep (loc K₁ Q) r := rr.mono (loc_le.trans (Gal_anti le1))
  obtain ⟨h5a, h5b⟩ := (hSim l m m K₁ Q _ _ t1 r1 r1).2.2.2.2.1 χ rfl
  have ci := h5a.1 c1'
  have ri : ∀ i, IsRep (loc K₁ Q) (c1 (χ i)) := fun i => TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => TensorProductLifting.isRep_diagonalCharacters_iff.1 r1 i
  choose a ha using fun i => char_wt hSim t1 (ri i) (ci i)
  have dD := h5b a ha
  obtain ⟨-, -, -, -, -, h2⟩ := id s1
  obtain ⟨X, e, -, -, h, d1, d2, -⟩ := h2 hl
  have u1 := (Lw.uniq m l K₁ Q _ h _ t1 r1 d2).1 dD
  have dK := (Lw.res m l K K₁ Q r r tK t1 (loc_mono le1) (rr.mono loc_le) rK (.refl _ _)).2 _ dH
  have u2 := (Lw.uniq m l K₁ Q r h _ t1 rK d1).1 dK
  exact ⟨χ, a, r1, c1', s1, fun g hg => reduction_eq_one_of_conj_eq_one ((e g hg).trans (kill g hg)), fun i => ⟨ri i, ci i, ha i⟩,
    fun τ hτ => (u1 τ hτ).symm.trans (u2 τ hτ)⟩

lemma isPlaceCMType_extension {K K₁ : Fld} {Φ : Set (Ideal Zb)} (c : IsPlaceCMType l K Φ) (hK : Fd K) (h1 : Fd K₁) (le : K ≤ K₁) :
    IsPlaceCMType l K₁ Φ :=
  ⟨c.max, fun P hP g hg => c.inv P hP g (Gal_anti le hg), fun P hm hl s hs hn =>
    c.cj P hm hl s (Gal_anti (hu.totally_real_subfield_mono le) hs) fun z => hn (hu.cm_key hK h1 le ⟨hs, z⟩)⟩

lemma not_out_smul {F : Fld} {T : Finset (Ideal Zb)} {P : Ideal Zb} {c : G} (hc : c ∈ Gal F)
    (h : ¬ GreenbergWilesCohomology.Out F T (c • P)) : ¬ GreenbergWilesCohomology.Out F T P := by
  obtain ⟨Q, hQ, g, hg, e⟩ := not_out h
  intro o
  refine o Q hQ ⟨c⁻¹ * g, mul_mem (inv_mem hc) hg, ?_⟩
  rw [mul_smul, ← e]
  simp

lemma cov_of {K : Fld} {Φ : Set (Ideal Zb)} {T : Finset (Ideal Zb)} (hK : Fd K) (c : IsPlaceCMType l K Φ)
    (cT : ∀ P : Ideal Zb, (P.IsMaximal ∧ (l : Zb) ∈ P ∧ P ∈ Φ) → ¬ GreenbergWilesCohomology.Out (kp K) T P)
    (P : Ideal Zb) (hm : P.IsMaximal) (hl : (l : Zb) ∈ P) : ¬ GreenbergWilesCohomology.Out (kp K) T P := by
  by_cases hP : P ∈ Φ
  · exact cT P ⟨hm, hl, hP⟩
  · obtain ⟨s, hs⟩ := mh1.exists_conj
    have cK : s ∈ Gal (kp K) := kb.conj_mem hs
    have sn : s ∉ Gal K := hK.1.cx s hs
    have hc := c.cj P hm hl s cK sn
    have hP' : s • P ∈ Φ := by
      by_contra z
      exact hP (hc.2 z)
    exact not_out_smul cK (cT _ ⟨smul_max _ hm, nat_mem_smul.2 hl, hP'⟩)

lemma map_add_eq_map_stepProductWeight {m u s : ℕ} {Φ : Set (Ideal Zb)} {a : Fin m → ℤ} {τ : Qb →+* Ql l} {A B y : ℤ}
    (hτ : ∃ P ∈ Φ, Induces τ P) (h : Finset.univ.val.map a = htx l Φ m s A τ) (hy : A + B = y) :
    (Finset.univ.val.map fun j : Fin (m * u) => a (finProdFinEquiv.symm j).1 +
        ((((finProdFinEquiv.symm j).2 : ℕ) : ℤ) + B)) = Finset.univ.val.map (stepProductWeight m u s y) := by
  have h' : Finset.univ.val.map a = Finset.univ.val.map fun i : Fin m => A + s * ((i : ℕ) : ℤ) := by
    rw [h, htx]
    simp only [sw, if_pos hτ]
    rw [← fin_map]
  have e : (Finset.univ.val.map (stepProductWeight m u s y)) = Finset.univ.val.map fun j : Fin (m * u) =>
      (fun i : Fin m => A + s * ((i : ℕ) : ℤ)) (finProdFinEquiv.symm j).1 +
        (fun k : Fin u => (((k : ℕ) : ℤ) + B)) (finProdFinEquiv.symm j).2 := by
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [stepProductWeight]
    rw [← hy]
    ring
  rw [e]
  refine (GaloisWeightFunction.map_pf1 a fun k : Fin u => (((k : ℕ) : ℤ) + B)).trans ?_
  rw [h']
  exact (GaloisWeightFunction.map_pf1 _ _).symm

end CMTypeCharacterWeights₃
end AutomorphyLifting.E
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
namespace T
open PolarisedDeformation.b2 PolarisedDeformation.mh1

theorem harrisInducedPairEveryRank_of_inducedUnramified (hFl : PolarisedDeformation.K.Fl) (hSim : PolarisedDeformation.K.Sim) (hF : E.T.HarrisInducedUnramifiedEveryRank) (hA : AutomorphyLifting.T.AdequateTensorInduced) (hIm : PolarisedDeformation.H.ImUp) :
    E.T.HarrisInducedPairEveryRank := by
  intro l m u e' _ uB aB Φ K ι rB om ou cm lm fdK rr cb bg
  have lp : l.Prime := Fact.out
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have : NumberField K := nf K
  choose Xf fXf gXf KXf kf cf up using fun b => hIm l m K (rB b) fdK (rr b)
  obtain ⟨X, hX⟩ : ∃ X, X = Xf false ⊔ Xf true := ⟨_, rfl⟩
  have fX : FiniteDimensional ℚ X := hX ▸ fd_sup (fXf false) (fXf true)
  have gX : GalOver ⊥ X := hX ▸ galOver_sup₃ (gXf false) (gXf true)
  have hle : ∀ b, Xf b ≤ X := fun b => by
    cases b
    · exact hX ▸ le_sup_left
    · exact hX ▸ le_sup_right
  have KX : K ≤ X := (KXf false).trans (hle false)
  have kill : ∀ b, ∀ g ∈ Gal X, red (rB b) g = 1 := fun b g hg => kf b g (Gal_anti (hle b) hg)
  have cX : cyc l ≤ X := (cf false).trans (hle false)
  choose N fN _ leN pN using fun b => exists_connects_crystalline_diagonal hFl fK (rr b) fun P h h' => (cb b P h h').1
  obtain ⟨N₀, f0, l0, n0, -⟩ := exists_normal' (fd_sup (fd_sup (fN false) (fN true)) fX)
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  have dv : IsSplitPlaceSetAwayFromEll l K (∅ : Set (Ideal Zb)) := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨K₁, t1, f1, dj1, -, sL⟩ := enlarge2 hFl fdK fX gX' f0 n0 dv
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
      ∀ τ, Induces τ Q → (Finset.univ.val.map fun i => a i τ) = htx l Φ m (uB b) (aB b) τ := fun b Q => by
    by_cases h : Q.IsMaximal ∧ (l : Zb) ∈ Q
    · obtain ⟨χ, a, p⟩ := CMTypeCharacterWeights₃.chars hSim le1 fK fK₁ (fN b) h.1 h.2 (pN b Q h.1 h.2) (subN b Q h.1 h.2) (rr b)
        (cb b Q h.1 h.2).2 fun g hg => kill b g (subX Q h.1 h.2 hg)
      exact ⟨χ, a, fun _ => p⟩
    · exact ⟨fun _ _ => 1, fun _ _ => 0, fun z => (h z).elim⟩
  choose x a hx using ch
  have cm1 : IsPlaceCMType l K₁ Φ := CMTypeCharacterWeights₃.isPlaceCMType_extension cm fdK f1 le1
  obtain ⟨T, rT, tT₀, cT₀⟩ := reps_of hFl f1.1.tr.1
    (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ P ∈ Φ})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2.1⟩
  have tT : ∀ Q ∈ T, Q.IsMaximal ∧ (l : Zb) ∈ Q := fun Q h => ⟨(tT₀ Q h).1, (tT₀ Q h).2.1⟩
  have tΦ : ∀ Q ∈ T, Q ∈ Φ := fun Q h => (tT₀ Q h).2.2
  have cT : ∀ P : Ideal Zb, (P.IsMaximal ∧ (l : Zb) ∈ P) → ¬ GreenbergWilesCohomology.Out (kp K₁) T P := fun P h =>
    CMTypeCharacterWeights₃.cov_of f1 cm1 cT₀ P h.1 h.2
  have hout : ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K₁) T Q) := fun Q hm' =>
    ⟨fun h => cT Q ⟨hm', h⟩, fun h => by
      obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
      exact nat_mem_smul.2 (tT Q' hQ').2⟩
  choose θe hθ using fun b : ℤ => exists_eps (l := l) b
  obtain ⟨Bz, hBz⟩ : ∃ Bz : Fin u → ℤ, ∀ k, Bz k = ((k : ℕ) : ℤ) + (-aB false - aB true) := ⟨_, fun _ => rfl⟩
  have sim0 : ∀ Q ∈ T, ∀ b : ℤ, IsRep (loc K₁ Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K₁ Q (c1 (θe b)) (fun _ => {b}) := fun Q h b => by
    have rq : IsRep (loc K₁ Q) (rB true) := (rr true).mono (loc_le.trans (Gal_anti le1))
    exact (hSim l m m K₁ Q _ _ ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ rq rq).2.2.2.2.2.1 b (θe b) (hθ b)
  obtain ⟨L, M, _, σ, θ, W, χ, tL, -, dj2, dj3, har, -, hW1, hred, hb⟩ :=
    hF l (m * u) e' true K₁ (X ⊔ K₁) ι Φ T (fun b => stepProductWeight m u (uB b) (-aB (!b)))
      (fun b Q j τ => a b Q (finProdFinEquiv.symm j).1 τ + Bz (finProdFinEquiv.symm j).2)
      (fun b Q j g => x b Q (finProdFinEquiv.symm j).1 g * θe (Bz (finProdFinEquiv.symm j).2) g) (Nat.mul_pos om ou) cm1 tΦ lm f1 (fd_sup fX inferInstance)
      (galOver_sup f1.1 rfl gX (inf_le_left.trans le_sup_right))
      rT hout (fun Q h => (sL Q (tT Q h).1 (tT Q h).2).1)
      (fun b Q h τ hτ => by
        simp only [hBz]
        exact CMTypeCharacterWeights₃.map_add_eq_map_stepProductWeight ⟨Q, tΦ Q h, hτ⟩ ((hx b Q (tT Q h)).2.2.2.2.2 τ hτ) (by cases b <;> simp <;> ring))
      (fun b Q h j => by
        obtain ⟨-, -, -, rd, ci, -⟩ := hx b Q (tT Q h)
        obtain ⟨-, -, -, rd', -, -⟩ := hx true Q (tT Q h)
        obtain ⟨c1, c2, c3⟩ := ci (finProdFinEquiv.symm j).1
        obtain ⟨d1, d2, d3⟩ := sim0 Q h (Bz (finProdFinEquiv.symm j).2)
        obtain ⟨e1, e2, e3⟩ := c1_mul hSim ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ c1 d1 c2 d2 c3 d3
        refine ⟨e1, e2, e3, fun g hg => ?_⟩
        have hg' : g ∈ loc K₁ Q := ⟨Ine_le_Dec Q hg.1, hg.2⟩
        rw [red_c1_mul (red_char (rd g hg') _), red_c1_mul (red_char (rd' g hg') _)])
  have fLd : FiniteDimensional ℚ L := har.fdL.1.fd
  have le2 := le_of_fieldTower₃ tL
  have leL := le1.trans le2
  have leM : K ≤ M := leL.trans har.le
  have djL : LinearlyDisjointFromGalois K L X := disj_trans dj1 (disj_mono dj2 le_sup_left)
  have djM : LinearlyDisjointFromGalois K M X := disj_trans dj1 (disj_mono dj3 le_sup_left)
  obtain ⟨T₁, r₁, t₁, c₁⟩ := reps_of hFl har.fdL.1.tr.1
    (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2.1⟩
  refine ⟨L, M, ‹_›, σ, θ, W, χ, T₁, t1.trans tL, har, hred,
    fun b => ⟨(hb b).1, TensorBigImage.irr_mono inf_le_left ((up b X M (hle b) leM djM).2.2 (bg b).1), fun b' => ?_⟩,
    r₁, fun P h => (t₁ P h).2.1, ?_, fun P h h' => spl_mono f1.1 har.fdL.1 le2 (sL P h h').1, ?_⟩
  · obtain ⟨e, -, i⟩ := up b X L (hle b) leL djL
    exact TensorBigImage.big_reduction_tensor hA om (Nat.mul_pos om ou) fK (rr b) (hb b').1.rep leL
      (cX.trans le_sup_left) (fun g hg => kill b g (Gal_anti le_sup_left hg)) (bg b) e (i (bg b).1)
      (hb b').2.1 (hb b').2.2.1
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
    obtain ⟨α, π₁, d1, e1⟩ := (hb true).2.2.2 Q hQ s hs
    obtain ⟨α', π₂, d2, e2⟩ := (hb false).2.2.2 Q hQ s hs
    obtain ⟨r0, c0, s0, rd0, -, -⟩ := hx false Q ⟨mQ₀, lQ₀⟩
    obtain ⟨r1, c1, s1, rd1, -, -⟩ := hx true Q ⟨mQ₀, lQ₀⟩
    obtain ⟨sa, ca, ra'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr false) r0 c0 s0 rd0
    obtain ⟨sb, -, rb'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr true) r1 c1 s1 rd1
    have iL : ∀ {n : ℕ} {ρ : Rep n (Ol l)}, IsRep (Gal K) ρ → IsRep (loc L (s • Q)) ρ := fun h =>
      h.mono (loc_le.trans (Gal_anti leL))
    refine sim_at1 hSim ⟨fLd, mQ, lQ⟩ (iL (rr false)) (iL (rr true)) ((hb true).1.rep.mono loc_le)
      ((hb false).1.rep.mono loc_le) sa sb ca ((hb true).1.ell _ mQ lQ).2.1 ((hb false).1.ell _ mQ lQ).2.1
      d1 d2 (hW1 rfl _ mQ lQ true) (hW1 rfl _ mQ lQ false) ra' rb' (phi finProdFinEquiv.symm π₁ π₂) fun u g hg => ?_
    rw [e1 _ g hg, e2 _ g hg]
    simp only [phi_fst, phi_snd]
    exact mul_left_comm _ _ _

end T
end AutomorphyLifting.E

end
end
