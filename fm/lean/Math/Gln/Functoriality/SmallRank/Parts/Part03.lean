import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
open PolarisedDeformation.mh1

lemma galOver_U {K N W : Fld} (hK : CM (kp K) K) (gN : GalOver (kp K) N) (gW : GalOver ⊥ W) :
    ∀ g ∈ Gal (kp K), ∀ h ∈ Gal (K ⊔ N ⊔ W), g * h * g⁻¹ ∈ Gal (K ⊔ N ⊔ W) := fun g hg h hh => by
  rw [Gal_sup, Gal_sup] at hh ⊢
  exact ⟨⟨conj_mem_gal_of_cm_kp hK hg hh.1.1, gN.2 g hg _ hh.1.2⟩, gW.2 g (Gal_bot g) _ hh.2⟩

theorem exL (hFl : PolarisedDeformation.K.Fl) {l : ℕ} {K X N : Fld} {D Z : Set (Ideal Zb)} (hK : Fd K)
    (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X) (fN : FiniteDimensional ℚ N)
    (gN : GalOver (kp K) N) (hD : IsSplitPlaceSetAwayFromEll l K D) (hZ : IsSplitPlaceSetAwayFromEll l K Z) (nD : D.Nonempty)
    (sp : ∀ P : Ideal Zb, (P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → loc (kp K) P ≤ Gal N) (hl : l.Prime) :
    ∃ L, FieldTower₃ K L ∧ Fd L ∧ LinearlyDisjointFromGalois (kp K) (kp L) X ∧ LinearlyDisjointFromGalois K L X ∧
      (∀ P : Ideal Zb, (P ∈ D ∨ P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → loc K P ≤ Gal L) ∧
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal L ≤ Gal N) ∧
      ∃ P ∈ D, ∃ g ∈ Gal (kp K), ¬ Same (kp L) P (g • P) := by
  have fK := hK.1.fd
  have fF : FiniteDimensional ℚ (kp K) := hK.1.tr.1
  obtain ⟨BD, hBD⟩ := hD.fin
  obtain ⟨BZ, hBZ⟩ := hZ.fin
  obtain ⟨n, hn⟩ := ram_bound fN
  let B₀ : Finset ℕ := BD ∪ BZ ∪ {l} ∪ Finset.range (n + 1)
  have hC := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨P₁, mP₁, oP₁, -⟩ := hC (kp K) N fN gN 1 (one_mem _) (B₀.filter Nat.Prime) (by simp +contextual)
  obtain ⟨p₁, pp₁, mp₁⟩ := exists_prime_under P₁
  let B₁ : Finset ℕ := B₀ ∪ {p₁}
  let A : Ideal Zb → Prop := fun P => P.IsMaximal ∧ ¬ Off B₁ P
  have sub : ∀ P, ¬ Off B₀ P → ¬ Off B₁ P := fun P h o => h fun p hp => o p (Finset.mem_union_left _ hp)
  have goodA : ∀ P : Ideal Zb, (P ∈ D ∨ P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → A P := fun P h => by
    rcases h with h | h | h
    · exact ⟨hD.max P h, sub P fun o => hBD P h fun p hp =>
        o p (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))⟩
    · exact ⟨hZ.max P h, sub P fun o => hBZ P h fun p hp =>
        o p (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp)))⟩
    · exact ⟨h.1, sub P fun o => o l (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))) hl h.2⟩
  obtain ⟨T, hT1, hT2, hT3⟩ := reps fF A B₁ fun P h => h
  have hA : ∀ P, A P → ∃ P₀ ∈ T, ∃ g ∈ Gal (kp K), P = g • P₀ := hT3
  obtain ⟨W, fW, gW, -, qW⟩ := hFl.2.1 K P₁ 2 fK mP₁ (by norm_num)
  let good : Ideal Zb → Prop := fun P => P ∈ D ∨ P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)
  have gInv : ∀ P, good P → ∀ g ∈ Gal (kp K), good (g • P) := fun P h g hg => by
    rcases h with h | h | h
    · exact .inl (hD.inv P h g hg)
    · exact .inr (.inl (hZ.inv P h g hg))
    · have := h.1
      refine .inr (.inr ⟨Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g), ?_⟩)
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have e : g⁻¹ • (l : Zb) = (l : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) l
      rw [e]; exact h.2
  let NP : Ideal Zb → Fld := fun P => if good P then K else K ⊔ N ⊔ W
  have fU : FiniteDimensional ℚ (K ⊔ N ⊔ W : Fld) := inferInstance
  obtain ⟨L, tw, fL, d1, d2, hS⟩ := hFl.1 K X T NP hK fX gX ⟨fun P h => (hT1 P h).1, hT2⟩ (fun P hP => by
    by_cases gd : good P
    · have e : NP P = K := if_pos gd
      rw [e]
      exact ⟨fK, fun g hg h hh => conj_mem_gal_of_cm_kp hK.1 hg.2 hh.2⟩
    · have e : NP P = K ⊔ N ⊔ W := if_neg gd
      rw [e]
      exact ⟨fU, fun g hg h hh => galOver_U hK.1 gN gW g hg.2 h hh.2⟩)
  have KL := le_of_fieldTower₃ tw
  have FK : Gal K ≤ Gal (kp K) := Gal_anti hK.1.le
  have c1 : ∀ P : Ideal Zb, good P → loc K P ≤ Gal L := fun P hP y hy => by
    obtain ⟨P₀, h0, g, hg, rfl⟩ := hA P (goodA P hP)
    have g0 : good P₀ := by simpa using gInv _ hP g⁻¹ (inv_mem hg)
    have hx := (loc_smul hK.1 hg).1 hy
    have e : NP P₀ = K := if_pos g0
    have := ((hS P₀ h0 g hg).2 (g⁻¹ * y * g)).2 ⟨hx, by rw [e]; exact hx.2⟩
    rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at this
    exact this.2
  have c2 : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal L ≤ Gal N := fun P mP nD' y hy => by
    by_cases off : Off B₁ P
    · obtain ⟨p, pp, mp⟩ := exists_prime_under P
      have np : n < p := by
        by_contra hlt
        exact off p (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_range.2 (by omega)))) pp mp
      exact hn p pp np P mP mp hy.1
    · obtain ⟨P₀, h0, g, hg, rfl⟩ := hA _ ⟨mP, off⟩
      have yF : y ∈ loc (kp K) (g • P₀) := ⟨Ine_le_Dec _ hy.1, FK (Gal_anti (le_of_fieldTower₃ tw) hy.2)⟩
      by_cases g0 : good P₀
      · rcases gInv _ g0 g hg with h | h | h
        · exact absurd h nD'
        · exact sp _ (.inl h) yF
        · exact sp _ (.inr h) yF
      · have e : NP P₀ = K ⊔ N ⊔ W := if_neg g0
        have := ((hS P₀ h0 g hg).2 (g⁻¹ * y * g)).1 (by
          rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group]
          exact ⟨Ine_le_Dec _ hy.1, hy.2⟩)
        rw [e] at this
        have h2 : g⁻¹ * y * g ∈ Gal N := Gal_anti (le_sup_right.trans le_sup_left) this.2
        simpa [mul_assoc] using gN.2 g hg _ h2
  have ne : L ≠ K := by
    intro eLK
    have a1 : A P₁ := ⟨mP₁, fun o => o p₁ (Finset.mem_union_right _ (by simp)) pp₁ mp₁⟩
    have oB : ∀ p ∈ B₀, p.Prime → (p : Zb) ∉ P₁ := fun p hp pp => oP₁ p (Finset.mem_filter.2 ⟨hp, pp⟩)
    have ng : ¬ good P₁ := fun h => by
      rcases h with h | h | h
      · exact hBD P₁ h fun p hp => oB p
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
      · exact hBZ P₁ h fun p hp => oB p
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp)))
      · exact oB l (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))) hl h.2
    obtain ⟨P₀, h0, g, hg, e1⟩ := hA _ a1
    have g0 : ¬ good P₀ := fun h => ng (e1 ▸ gInv _ h g hg)
    have e : NP P₀ = K ⊔ N ⊔ W := if_neg g0
    have l1 : loc K P₁ ≤ Gal (K ⊔ W) := fun y hy => by
      have := ((hS P₀ h0 g hg).2 (g⁻¹ * y * g)).1 (by
        rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group, ← e1, eLK]; exact hy)
      rw [e] at this
      have h2 := galOver_U hK.1 gN gW g hg _ this.2
      rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at h2
      exact Gal_anti (sup_le (le_sup_left.trans le_sup_left) le_sup_right) h2
    have := ke.residueCard_le_of_decomposition_le_gal fK mP₁ l1
    rw [qW] at this
    have q1 := WeilDeligneTheory.one_lt_residueCard₁₃ K P₁
    nlinarith
  refine ⟨L, tw, fL, d1, d2, c1, c2, ?_⟩
  have nle : ¬ Gal (kp K) ≤ Gal (kp L) := fun hle => ne (le_antisymm
    (fun x hx => mem_of_fixed fun s hs => mem_Gal.1 (hu.cm_key hK fL KL ⟨hle (FK hs), hs⟩) x hx) KL)
  obtain ⟨g, hg, gn⟩ := Set.not_subset.1 nle
  obtain ⟨P, hP⟩ := nD
  refine ⟨P, hP, g, hg, fun ⟨h, hh, e⟩ => gn ?_⟩
  have hF : h ∈ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono KL) hh
  have g1 : h⁻¹ * g ∈ Gal (kp K) := mul_mem (inv_mem hF) hg
  have m : h⁻¹ * g ∈ loc (kp K) P := ⟨MulAction.mem_stabilizer_iff.2 (by
    rw [mul_smul, e, inv_smul_smul]), g1⟩
  have m2 : h⁻¹ * g ∈ Gal L := c1 P (.inl hP) ⟨m.1, hD.spl P hP m⟩
  have m3 : h⁻¹ * g ∈ Gal (kp L) := Gal_anti inf_le_left m2
  simpa using mul_mem hh m3
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
open PolarisedDeformation.mh1 PolarisedDeformation.hf

def OddPrimeCyclicStep (Y a b : Fld) : Prop := ∃ d : ℕ, Odd d ∧ d.Prime ∧ a ≤ b ∧ ∃ ξ : G → Multiplicative (ZMod d),
  IsHom (Gal a) ξ ∧ (∀ g ∈ Gal a, ξ g = 1 ↔ g ∈ Gal b) ∧ ∃ s ∈ Gal a ⊓ Gal Y, ξ s = Multiplicative.ofAdd 1

structure Pre (F Y E N M₀ : Fld) {A : Type} [CommGroup A] (Θ : G → A) : Prop where
  trN : TR N
  gal : GalOver F N
  FE : F ≤ E
  EN : E ≤ N
  MN : M₀ ≤ N
  FM : F ≤ M₀
  hom : IsHom (Gal E) Θ
  ker : ∀ g ∈ Gal E, Θ g = 1 ↔ g ∈ Gal N
  sur : ∀ a, ∃ g ∈ Gal E ⊓ Gal Y, Θ g = a
  tow : Relation.ReflTransGen (OddPrimeCyclicStep Y) E N
  cap : Gal N = Gal M₀ ⊓ Gal E
  two : (E = F ∧ M₀ = N) ∨ ∃ r ∈ Gal M₀ ⊓ Gal Y, r ∉ Gal E ∧
    ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E

theorem fd_tr {L T : Fld} (hL : Fd L) (hT : TR T) : Fd (T ⊔ L) := by
  have fL := hL.1.fd
  have fT := hT.1
  have key : ∀ g ∈ Gal (kp (T ⊔ L)), g ∈ Gal L → g ∈ Gal (T ⊔ L) := fun g hg m => by
    rw [Gal_sup]
    exact ⟨Gal_anti (totallyReal_le_maximalRealSubfield hT le_sup_left) hg, m⟩
  have kL : Gal (kp (T ⊔ L)) ≤ Gal (kp L) := Gal_anti (hu.totally_real_subfield_mono le_sup_right)
  refine ⟨⟨totallyReal_maximalRealSubfield₂ _, inf_le_left, inferInstance, fun g hg h hh gn hn => ?_, fun c hc m => ?_,
    fun P _ g hg => ?_⟩, ?_, ?_⟩
  · exact key _ (mul_mem hg hh) (hL.1.two g (kL hg) h (kL hh) (fun z => gn (key g hg z))
      (fun z => hn (key h hh z)))
  · exact hL.1.cx c hc (Gal_anti le_sup_right m)
  · exact key g hg.2 (hL.1.unr P ‹_› ⟨hg.1, kL hg.2⟩)
  · obtain ⟨E, a, b, c⟩ := hL.2.1
    exact ⟨E, a, b.trans le_sup_right, c⟩
  · obtain ⟨m, x, a, b, c⟩ := hL.2.2
    exact ⟨m, x, a, le_sup_right (a := T) b, c⟩

section
variable {A : Type} [CommGroup A] {H : Subgroup G} {Θ : G → A} (hΘ : IsHom H Θ)
include hΘ
lemma th_one : Θ 1 = 1 := by
  have := hΘ 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm
lemma th_inv {g : G} (hg : g ∈ H) : Θ g⁻¹ = (Θ g)⁻¹ := by
  have := hΘ g hg _ (inv_mem hg)
  rw [mul_inv_cancel, th_one hΘ] at this
  exact eq_inv_of_mul_eq_one_right this.symm
lemma th_div {g h : G} (hg : g ∈ H) (hh : h ∈ H) : Θ (g⁻¹ * h) = (Θ g)⁻¹ * Θ h := by
  rw [hΘ _ (inv_mem hg) _ hh, th_inv hΘ hg]
end

lemma cs_le {Y a b : Fld} (h : Relation.ReflTransGen (OddPrimeCyclicStep Y) a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => obtain ⟨d, -, -, l, -⟩ := s; exact ih.trans l

lemma tr_le {T T' : Fld} (h : T ≤ T') (hT : TR T') : TR T :=
  haveI := hT.1
  tr_of (fd_le h) fun _ hc => Gal_anti h (tr_conj hT hc)

structure Cx (K L F Y E N M₀ : Fld) {A : Type} [CommGroup A] (Θ : G → A) : Prop where
  hL : Fd L
  FLeL₂ : F ≤ L
  pre : Pre F Y E N M₀ Θ
  KLeY₂ : K ≤ Y
  KL : K ≤ L
  hK : Fd K
  d : LinearlyDisjointFromGalois K L (Y ⊔ N)
  ram : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal L ≤ Gal N

def e2 (E : Fld) (g : G) : Multiplicative (ZMod 2) := if g ∈ Gal E then 1 else Multiplicative.ofAdd 1

lemma e2_hom {F E : Fld} (FE : F ≤ E) (two : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E)
    {H : Subgroup G} (hH : H ≤ Gal F) : IsHom H (e2 E) := fun a ha b hb => by
  have lf := Gal_anti FE
  by_cases ea : a ∈ Gal E <;> by_cases eb : b ∈ Gal E
  · simp [e2, ea, eb, mul_mem ea eb]
  · have : a * b ∉ Gal E := fun m => eb (by simpa using mul_mem (inv_mem ea) m)
    simp [e2, ea, eb, this]
  · have : a * b ∉ Gal E := fun m => ea (by simpa using mul_mem m (inv_mem eb))
    simp [e2, ea, eb, this]
  · have := two a (hH ha) b (hH hb) ea eb
    simp only [e2, ea, eb, this, if_true, if_false]
    decide

lemma st2 {F E a b : Fld} (fa : Fd a) (fb : Fd b) (ab : a ≤ b) (FE : F ≤ E) (hF : Gal a ≤ Gal F)
    (two : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E)
    (hk : ∀ g ∈ Gal a, g ∈ Gal E ↔ g ∈ Gal b) {s : G} (hs : s ∈ Gal a) (sn : s ∉ Gal E)
    (hr : ∀ P : Ideal Zb, P.IsMaximal → Spl a P ∨ Ine P ⊓ Gal a ≤ Gal b) : Step 2 a b :=
  ⟨fa, fb, Nat.prime_two, ab, ⟨e2 E, e2_hom FE two hF, fun g hg => by
    rw [← hk g hg]
    by_cases e : g ∈ Gal E
    · simp [e2, e]
    · simp only [e2, e, if_false, iff_false]; decide, s, hs, by simp [e2, sn]⟩, hr⟩

namespace Cx
variable {K L F Y E N M₀ : Fld} {A : Type} [CommGroup A] {Θ : G → A} (C : Cx K L F Y E N M₀ Θ)
include C
lemma lift {g : G} (hg : g ∈ Gal Y) : ∃ h ∈ Gal L, h ∈ Gal Y ∧ h⁻¹ * g ∈ Gal N := by
  obtain ⟨h, hh, e⟩ := C.d g (Gal_anti C.KLeY₂ hg)
  rw [Gal_sup] at e
  exact ⟨h, hh, by simpa using mul_mem hg (inv_mem e.1), e.2⟩

theorem step {a b : Fld} (hs : OddPrimeCyclicStep Y a b) (hb : b ≤ N) : ∃ e, Odd e ∧ Step e (a ⊔ L) (b ⊔ L) := by
  obtain ⟨d', od, dp, ab, ξ, hξ, hk, s, hs', hs1⟩ := hs
  have fa := fd_tr C.hL (tr_le (ab.trans hb) C.pre.trN)
  have fb := fd_tr C.hL (tr_le hb C.pre.trN)
  have ga : Gal (a ⊔ L) ≤ Gal a := Gal_anti le_sup_left
  have gl : Gal (a ⊔ L) ≤ Gal L := Gal_anti le_sup_right
  have gb : Gal N ≤ Gal a := Gal_anti (ab.trans hb)
  refine ⟨d', od, fa, fb, dp, sup_le_sup_right ab _, ⟨ξ, fun x hx y hy => hξ x (ga hx) y (ga hy),
    fun g hg => ?_, ?_⟩, fun P hP => ?_⟩
  · rw [hk g (ga hg), Gal_sup]
    exact ⟨fun z => ⟨z, gl hg⟩, fun z => z.1⟩
  · obtain ⟨h, hL', hY, hN⟩ := C.lift hs'.2
    have s1 : s ∈ Gal a := hs'.1
    have ha : h ∈ Gal a := by simpa using mul_mem s1 (inv_mem (gb hN))
    refine ⟨h, by rw [Gal_sup]; exact ⟨ha, hL'⟩, ?_⟩
    have e := hξ h ha _ (gb hN)
    rw [mul_inv_cancel_left, (hk _ (gb hN)).2 (Gal_anti hb hN), mul_one] at e
    exact e.symm.trans hs1
  · rcases C.ram P hP with h | h
    · exact .inl (hu.spl_mono C.hK fa (C.KL.trans le_sup_right) h)
    · refine .inr fun g hg => ?_
      rw [Gal_sup]
      exact ⟨Gal_anti hb (h ⟨hg.1, gl hg.2⟩), gl hg.2⟩

theorem twr : Relation.ReflTransGen OddStep₂ (E ⊔ L) (N ⊔ L) := by
  have aux : ∀ a, Relation.ReflTransGen (OddPrimeCyclicStep Y) a N → Relation.ReflTransGen OddStep₂ (a ⊔ L) (N ⊔ L) := fun a t => by
    induction t using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b s rest ih =>
      obtain ⟨e, oe, st⟩ := C.step s (cs_le rest)
      exact Relation.ReflTransGen.head ⟨e, oe, st⟩ ih
  exact aux E C.pre.tow

lemma ex_sig (a : A) : ∃ h ∈ Gal E ⊓ Gal L, h ∈ Gal Y ∧ Θ h = a := by
  obtain ⟨g, hg, e⟩ := C.pre.sur a
  obtain ⟨h, hL', hY, hN⟩ := C.lift hg.2
  have gE : Gal N ≤ Gal E := Gal_anti C.pre.EN
  have g1 : g ∈ Gal E := hg.1
  have hE : h ∈ Gal E := by simpa using mul_mem g1 (inv_mem (gE hN))
  refine ⟨h, ⟨hE, hL'⟩, hY, ?_⟩
  have e2 := C.pre.hom h hE _ (gE hN)
  rw [mul_inv_cancel_left, (C.pre.ker _ (gE hN)).2 hN, mul_one] at e2
  exact e2.symm.trans e

lemma dec {g : G} (hg : g ∈ Gal L) : ∃ h ∈ Gal E ⊓ Gal L, h⁻¹ * g ∈ Gal M₀ ⊓ Gal L := by
  have gF : Gal L ≤ Gal F := Gal_anti C.FLeL₂
  rcases C.pre.two with ⟨e, -⟩ | ⟨r, hr, rn, two⟩
  · exact ⟨g, ⟨e ▸ gF hg, hg⟩, by simp [one_mem]⟩
  by_cases m : g ∈ Gal E
  · exact ⟨g, ⟨m, hg⟩, by simp [one_mem]⟩
  obtain ⟨h, hL', hY, hN⟩ := C.lift hr.2
  have r1 : r ∈ Gal M₀ := hr.1
  have gM : Gal N ≤ Gal M₀ := Gal_anti C.pre.MN
  have gE : Gal N ≤ Gal E := Gal_anti C.pre.EN
  have hM : h ∈ Gal M₀ := by simpa using mul_mem r1 (inv_mem (gM hN))
  have hn : h ∉ Gal E := fun z => rn (by simpa using mul_mem z (gE hN))
  have hi : h⁻¹ ∉ Gal E := fun z => hn (by simpa using inv_mem z)
  have := two g (gF hg) h⁻¹ (gF (inv_mem hL')) m hi
  have m2 : g * h⁻¹ ∈ Gal L := mul_mem hg (inv_mem hL')
  exact ⟨g * h⁻¹, ⟨this, m2⟩, by simpa using (⟨hM, hL'⟩ : h ∈ Gal M₀ ⊓ Gal L)⟩

theorem har {c : ℕ} (oc : Odd c) (ε : Fin c ≃ A) : ∃ σ : Fin c → G,
    HarrisFields c L (M₀ ⊔ L) (N ⊔ L) (E ⊔ L) σ ∧ ∀ j, σ j ∈ Gal E ∧ σ j ∈ Gal L ∧ σ j ∈ Gal Y ∧ Θ (σ j) = ε j := by
  choose σ h1 h2 h3 using fun j => C.ex_sig (ε j)
  have hL := C.hL
  have trN := C.pre.trN
  have gF : Gal L ≤ Gal F := Gal_anti C.FLeL₂
  have gEF : Gal E ≤ Gal F := Gal_anti C.pre.FE
  have trF : TR F := tr_le (C.pre.FE.trans C.pre.EN) trN
  have kF : F ≤ kp L := totallyReal_le_maximalRealSubfield trF C.FLeL₂
  have fM := fd_tr hL (tr_le C.pre.MN trN)
  have fN := fd_tr hL trN
  have fE := fd_tr hL (tr_le C.pre.EN trN)
  have s1 : ∀ j, σ j ∈ Gal E := fun j => (h1 j).1
  have s2 : ∀ j, σ j ∈ Gal L := fun j => (h1 j).2
  have cap : Gal (N ⊔ L) = Gal (M₀ ⊔ L) ⊓ Gal (E ⊔ L) := by
    rw [Gal_sup, Gal_sup, Gal_sup, C.pre.cap]
    exact inf_inf_distrib_right _ _ _
  refine ⟨σ, ⟨oc, hL, fM, le_sup_right, ?_, C.twr, cap, fun j => ?_, fun j c' hc => ?_, fun g hg => ?_,
    fun g hg h hh => ?_, fun a ha b hb => ?_⟩, fun j => ⟨s1 j, s2 j, h2 j, h3 j⟩⟩
  · rcases C.pre.two with ⟨e, e'⟩ | ⟨r, hr, rn, two⟩
    · exact .inl ⟨by rw [e]; exact sup_eq_right.2 C.FLeL₂, by rw [e']⟩
    obtain ⟨h, hL', hY, hN⟩ := C.lift hr.2
    have r1 : r ∈ Gal M₀ := hr.1
    have gM : Gal N ≤ Gal M₀ := Gal_anti C.pre.MN
    have gE : Gal N ≤ Gal E := Gal_anti C.pre.EN
    have hM : h ∈ Gal M₀ := by simpa using mul_mem r1 (inv_mem (gM hN))
    have hn : h ∉ Gal E := fun z => rn (by simpa using mul_mem z (gE hN))
    have gl : Gal (M₀ ⊔ L) ≤ Gal L := Gal_anti le_sup_right
    refine .inr ⟨st2 hL fE le_sup_right C.pre.FE gF two (fun g hg => ?_) hL' hn fun P hP => ?_,
      st2 fM fN (sup_le_sup_right C.pre.MN _) C.pre.FE (gl.trans gF) two (fun g hg => ?_)
        (by rw [Gal_sup]; exact ⟨hM, hL'⟩) hn fun P hP => ?_⟩
    · rw [Gal_sup]; exact ⟨fun z => ⟨z, hg⟩, fun z => z.1⟩
    · rcases C.ram P hP with q | q
      · exact .inl (hu.spl_mono C.hK hL C.KL q)
      · refine .inr fun g hg => ?_
        rw [Gal_sup]
        exact ⟨gE (q hg), hg.2⟩
    · rw [cap]
      have a := hg
      exact ⟨fun z => ⟨a, by rw [Gal_sup]; exact ⟨z, gl a⟩⟩, fun z => (by
        have := z.2; rw [Gal_sup] at this; exact this.1)⟩
    · rcases C.ram P hP with q | q
      · exact .inl (hu.spl_mono C.hK fM (C.KL.trans le_sup_right) q)
      · refine .inr fun g hg => ?_
        rw [Gal_sup]
        exact ⟨q ⟨hg.1, gl hg.2⟩, gl hg.2⟩
  · have m : σ j ∈ Gal (E ⊔ L) := by rw [Gal_sup]; exact h1 j
    exact ⟨m, Gal_anti inf_le_left m⟩
  · have cN : c' ∈ Gal N := tr_conj trN hc
    have cK : c' ∈ Gal (kp L) := hu.conj_mem hc
    have kl : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
    have sk := kl (s2 j)
    rw [Gal_sup]
    refine ⟨mul_mem ?_ cN, hL.1.two _ (mul_mem (mul_mem (inv_mem sk) cK) sk) _ cK (fun z => hL.1.cx c' hc ?_)
      (hL.1.cx c' hc)⟩
    · simpa using C.pre.gal.2 _ (inv_mem (gEF (s1 j))) c' cN
    · simpa [mul_assoc] using mul_mem (mul_mem (s2 j) z) (inv_mem (s2 j))
  · obtain ⟨h, hh, hm⟩ := C.dec hg
    have gM : Gal N ≤ Gal M₀ := Gal_anti C.pre.MN
    have inM : ∀ x, x ∈ Gal M₀ ⊓ Gal L → x ∈ Gal (M₀ ⊔ L) := fun x hx => by rw [Gal_sup]; exact hx
    have key : ∀ j, Θ (σ j) = Θ h → (σ j)⁻¹ * g ∈ Gal (M₀ ⊔ L) := fun j e => by
      have a1 : (σ j)⁻¹ * h ∈ Gal N := (C.pre.ker _ (mul_mem (inv_mem (s1 j)) hh.1)).1 (by
        rw [th_div C.pre.hom (s1 j) hh.1, e, inv_mul_cancel])
      have h2' : h ∈ Gal L := hh.2
      have a2 : (σ j)⁻¹ * h ∈ Gal M₀ ⊓ Gal L := Subgroup.mem_inf.2 ⟨gM a1, mul_mem (inv_mem (s2 j)) h2'⟩
      have := inM _ (mul_mem a2 hm)
      simpa [mul_assoc] using this
    refine ⟨ε.symm (Θ h), key _ (by rw [h3, ε.apply_symm_apply]), fun i hi => ε.injective ?_⟩
    have hj := key (ε.symm (Θ h)) (by rw [h3, ε.apply_symm_apply])
    have a1 : (σ i)⁻¹ * σ (ε.symm (Θ h)) ∈ Gal (M₀ ⊔ L) := by
      simpa [mul_assoc] using mul_mem hi (inv_mem hj)
    have a2 : (σ i)⁻¹ * σ (ε.symm (Θ h)) ∈ Gal (E ⊔ L) := by
      rw [Gal_sup]
      exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (s1 i)) (s1 _), mul_mem (inv_mem (s2 i)) (s2 _)⟩
    have a3 : (σ i)⁻¹ * σ (ε.symm (Θ h)) ∈ Gal (N ⊔ L) := cap ▸ ⟨a1, a2⟩
    rw [Gal_sup] at a3
    have a4 := (C.pre.ker _ (mul_mem (inv_mem (s1 i)) (s1 _))).2 a3.1
    rw [th_div C.pre.hom (s1 i) (s1 _), inv_mul_eq_one] at a4
    rw [← h3, ← h3, a4]
  · rw [Gal_sup] at hh ⊢
    exact ⟨C.pre.gal.2 g (Gal_anti kF hg) h hh.1, conj_mem_gal_of_cm_kp hL.1 hg hh.2⟩
  · rw [Gal_sup] at ha hb ⊢
    have a1 : a ∈ Gal E := ha.1
    have b1 : b ∈ Gal E := hb.1
    have a2 : a ∈ Gal L := ha.2
    have b2 : b ∈ Gal L := hb.2
    refine Subgroup.mem_inf.2 ⟨(C.pre.ker _ (mul_mem (mul_mem (mul_mem a1 b1) (inv_mem a1)) (inv_mem b1))).1 ?_,
      mul_mem (mul_mem (mul_mem a2 b2) (inv_mem a2)) (inv_mem b2)⟩
    have hom := C.pre.hom
    rw [hom _ (mul_mem (mul_mem a1 b1) (inv_mem a1)) _ (inv_mem b1), hom _ (mul_mem a1 b1) _ (inv_mem a1),
      hom _ a1 _ b1, th_inv hom a1, th_inv hom b1]
    simp
end Cx
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
open PolarisedDeformation.mh1 PolarisedDeformation.hf

structure LocalRamificationData (l : ℕ) (F E N : Fld) (D Z : Set (Ideal Zb)) {A : Type} (Θ : G → A) (f e : ℕ) : Prop where
  sp : ∀ P : Ideal Zb, (P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → loc F P ≤ Gal N
  dE : ∀ P ∈ D, loc F P ≤ Gal E
  dS : ∀ P ∈ D, ∀ a, ∃ g ∈ loc F P, Θ g = a
  dq : ∀ P ∈ D, GaloisComparison.qq N P = GaloisComparison.qq F P ^ f
  dr : ∀ P ∈ D, (Ine P ⊓ Gal N).relIndex (Ine P ⊓ Gal F) = e

lemma Pre.exists_mem_gal_inv_mul_mem_gal {F Y E N M₀ : Fld} {A : Type} [CommGroup A] {Θ : G → A} (p : Pre F Y E N M₀ Θ) (FY : F ≤ Y)
    {g : G} (hg : g ∈ Gal F) : ∃ y ∈ Gal Y, y⁻¹ * g ∈ Gal N := by
  have base : ∀ x ∈ Gal E, ∃ y ∈ Gal Y, y⁻¹ * x ∈ Gal N := fun x hx => by
    obtain ⟨y, hy, e⟩ := p.sur (Θ x)
    have y1 : y ∈ Gal E := hy.1
    exact ⟨y, hy.2, (p.ker _ (mul_mem (inv_mem y1) hx)).1 (by rw [th_div p.hom y1 hx, e, inv_mul_cancel])⟩
  by_cases m : g ∈ Gal E
  · exact base g m
  rcases p.two with ⟨e, -⟩ | ⟨r, hr, rn, two⟩
  · exact absurd (e ▸ hg) m
  have rY : r ∈ Gal Y := hr.2
  have rF : r ∈ Gal F := Gal_anti FY rY
  have ri : r⁻¹ ∉ Gal E := fun z => rn (by simpa using inv_mem z)
  obtain ⟨y, hy, e⟩ := base _ (two g hg r⁻¹ (inv_mem rF) m ri)
  refine ⟨y * r, mul_mem hy rY, ?_⟩
  have := p.gal.2 r⁻¹ (inv_mem rF) _ e
  simpa [mul_assoc] using this

theorem mainOf (hFl : PolarisedDeformation.K.Fl) {l : ℕ} (hl : l.Prime) {K X Y E N M₀ : Fld} {D Z : Set (Ideal Zb)} {A : Type}
    [CommGroup A] {Θ : G → A} {f e c : ℕ} (hK : Fd K) (XY : X ≤ Y) (KY : K ≤ Y) (fY : FiniteDimensional ℚ Y)
    (gY : GalOver (kp K) Y) (hD : IsSplitPlaceSetAwayFromEll l K D) (hZ : IsSplitPlaceSetAwayFromEll l K Z) (nD : D.Nonempty)
    (pre : Pre (kp K) Y E N M₀ Θ) (pl : LocalRamificationData l (kp K) E N D Z Θ f e) (oc : Odd c) (ε : Fin c ≃ A) :
    ∃ (L : Fld) (σ : Fin c → G), FieldTower₃ K L ∧ LinearlyDisjointFromGalois (kp K) (kp L) X ∧ LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K (N ⊔ L) X ∧
      HarrisFields c L (M₀ ⊔ L) (N ⊔ L) (E ⊔ L) σ ∧
      (∀ P : Ideal Zb, (P ∈ D ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → loc K P ≤ Gal L) ∧
      (∀ P ∈ Z, Ine P ⊓ Gal K ≤ Gal L ∧ loc L P ≤ Gal (N ⊔ L)) ∧
      (∃ P ∈ D, ∃ g ∈ Gal (kp K), ¬ Same (kp L) P (g • P)) ∧
      (∀ P ∈ D, GaloisComparison.qq (N ⊔ L) P = GaloisComparison.qq K P ^ f ∧
        (Ine P ⊓ Gal (N ⊔ L)).relIndex (Ine P ⊓ Gal K) = e) ∧
      (∀ P ∈ D, loc L P ≤ Gal (E ⊔ L) ∧ ∀ j, ∃ g ∈ loc L P, (σ j)⁻¹ * g ∈ Gal (M₀ ⊔ L)) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal (N ⊔ L)) ∧
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal L ≤ Gal (N ⊔ L)) ∧
      Cx K L (kp K) Y E N M₀ Θ ∧ ∀ j, σ j ∈ Gal E ∧ σ j ∈ Gal L ∧ σ j ∈ Gal Y ∧ Θ (σ j) = ε j := by
  have fN := pre.trN.1
  have fK := hK.1.fd
  have gX : GalOver (kp K) (Y ⊔ N) := ⟨hK.1.le.trans (KY.trans le_sup_left), fun g hg h hh => by
    rw [Gal_sup] at hh ⊢
    exact ⟨gY.2 g hg _ hh.1, pre.gal.2 g hg _ hh.2⟩⟩
  obtain ⟨L, tw, fL, d1, d2, c1, c2, c3⟩ := exL hFl (X := Y ⊔ N) hK inferInstance gX fN pre.gal hD hZ nD pl.sp hl
  have KL := le_of_fieldTower₃ tw
  have FK := hK.1.le
  have sD : ∀ P ∈ D, loc (kp K) P ≤ loc K P := fun P hP y hy => ⟨hy.1, hD.spl P hP hy⟩
  have kF : Gal L ≤ Gal (kp K) := Gal_anti (FK.trans KL)
  have gN : Gal (N ⊔ L) = Gal N ⊓ Gal L := Gal_sup _ _
  have C : Cx K L (kp K) Y E N M₀ Θ := ⟨fL, FK.trans KL, pre, KY, KL, hK, d2, fun P hP => by
    by_cases m : P ∈ D
    · exact .inl (hD.spl P m)
    · exact .inr (c2 P hP m)⟩
  obtain ⟨σ, hr, hσ⟩ := C.har oc ε
  have locN : ∀ P, (∀ y ∈ Gal L, y ∈ Dec P → y ∈ Gal N) → loc L P ≤ Gal (N ⊔ L) := fun P h y hy => by
    rw [gN]; exact ⟨h y hy.2 hy.1, hy.2⟩
  refine ⟨L, σ, tw, disj_mono d1 (XY.trans le_sup_left), disj_mono d2 (XY.trans le_sup_left), ?_, hr,
    fun P hP => c1 P (hP.elim .inl (.inr ∘ .inr)), fun P hP => ⟨fun y hy => c1 P (.inr (.inl hP))
      ⟨Ine_le_Dec P hy.1, hy.2⟩, locN P fun y a b => pl.sp P (.inl hP) ⟨b, kF a⟩⟩, c3, fun P hP => ?_,
    fun P hP => ⟨fun y hy => ?_, fun j => ?_⟩, fun P mP hl' => locN P fun y a b => pl.sp P (.inr ⟨mP, hl'⟩) ⟨b, kF a⟩,
    fun P mP nd y hy => by rw [gN]; exact ⟨c2 P mP nd hy, hy.2⟩, C, hσ⟩
  · intro g hg
    obtain ⟨y, hy, hn⟩ := pre.exists_mem_gal_inv_mul_mem_gal (FK.trans KY) (Gal_anti FK hg)
    have yK : y ∈ Gal K := Gal_anti KY hy
    have yF : y ∈ Gal (kp K) := Gal_anti FK yK
    have aN : g * y⁻¹ ∈ Gal N := by
      simpa [mul_assoc] using pre.gal.2 y yF _ hn
    obtain ⟨h, hh, e⟩ := d2 (g * y⁻¹) (mul_mem hg (inv_mem yK))
    rw [Gal_sup] at e
    have e1 : h⁻¹ * (g * y⁻¹) ∈ Gal Y := e.1
    have e2 : h⁻¹ * (g * y⁻¹) ∈ Gal N := e.2
    refine ⟨h, ?_, Gal_anti XY (by simpa [mul_assoc] using mul_mem e1 hy)⟩
    rw [gN]
    exact Subgroup.mem_inf.2 ⟨by simpa [mul_assoc] using mul_mem aN (inv_mem e2), hh⟩
  · have mP := hD.max P hP
    have fNL : FiniteDimensional ℚ (N ⊔ L : Fld) := by
      have := fL.1.fd
      infer_instance
    have fF : FiniteDimensional ℚ (kp K) := hK.1.tr.1
    have e1 : loc (N ⊔ L) P = loc N P := le_antisymm (fun y hy => ⟨hy.1, Gal_anti le_sup_left hy.2⟩)
      fun y hy => ⟨hy.1, by
        have yF : y ∈ loc (kp K) P := ⟨hy.1, Gal_anti (pre.FE.trans pre.EN) hy.2⟩
        rw [gN]; exact ⟨hy.2, c1 P (.inl hP) (sD P hP yF)⟩⟩
    have e2 : loc (kp K) P = loc K P := le_antisymm (sD P hP) fun y hy => ⟨hy.1, Gal_anti FK hy.2⟩
    have i1 : Ine P ⊓ Gal (N ⊔ L) = Ine P ⊓ Gal N := le_antisymm (fun y hy => ⟨hy.1, Gal_anti le_sup_left hy.2⟩)
      fun y hy => ⟨hy.1, by
        have yF : y ∈ loc (kp K) P := ⟨Ine_le_Dec P hy.1, Gal_anti (pre.FE.trans pre.EN) hy.2⟩
        rw [gN]; exact ⟨hy.2, c1 P (.inl hP) (sD P hP yF)⟩⟩
    have i2 : Ine P ⊓ Gal K = Ine P ⊓ Gal (kp K) := le_antisymm (fun y hy => ⟨hy.1, Gal_anti FK hy.2⟩)
      fun y hy => ⟨hy.1, hD.spl P hP ⟨Ine_le_Dec P hy.1, hy.2⟩⟩
    rw [ke.residueCard_eq_of_decomposition_eq fNL fN mP e1, pl.dq P hP, ke.residueCard_eq_of_decomposition_eq fF fK mP e2, i1, i2]
    exact ⟨rfl, pl.dr P hP⟩
  · rw [Gal_sup]
    exact ⟨pl.dE P hP ⟨hy.1, kF hy.2⟩, hy.2⟩
  · obtain ⟨g, hg, e⟩ := pl.dS P hP (Θ (σ j))
    have gL : g ∈ Gal L := c1 P (.inl hP) (sD P hP hg)
    have gE := pl.dE P hP hg
    have a1 : (σ j)⁻¹ * g ∈ Gal N := (pre.ker _ (mul_mem (inv_mem (hσ j).1) gE)).1 (by
      rw [th_div pre.hom (hσ j).1 gE, e, inv_mul_cancel])
    refine ⟨g, ⟨hg.1, gL⟩, ?_⟩
    rw [Gal_sup]
    exact Subgroup.mem_inf.2 ⟨Gal_anti pre.MN a1, mul_mem (inv_mem (hσ j).2.1) gL⟩
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
open PolarisedDeformation.mh1 PolarisedDeformation.hf

lemma le_of_gal_le_gal {a b : Fld} (h : Gal b ≤ Gal a) : a ≤ b :=
  fun x hx => mem_of_fixed fun s hs => mem_Gal.1 (h hs) x hx

lemma exists_field_cut_out_by_character {a N₀ : Fld} {A : Type} [CommGroup A] (fa : FiniteDimensional ℚ a) (fN : FiniteDimensional ℚ N₀)
    {χ : G → A} (hom : IsHom (Gal a) χ) (fin : ∀ g ∈ Gal a, g ∈ Gal N₀ → χ g = 1) :
    ∃ b : Fld, FiniteDimensional ℚ b ∧ a ≤ b ∧ ∀ g, g ∈ Gal b ↔ g ∈ Gal a ∧ χ g = 1 := by
  let H : Subgroup G :=
    { carrier := {g | g ∈ Gal a ∧ χ g = 1}
      one_mem' := ⟨one_mem _, th_one hom⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by rw [hom x hx.1 y hy.1, hx.2, hy.2, one_mul]⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by rw [th_inv hom hx.1, hx.2, inv_one]⟩ }
  obtain ⟨b, fb, e⟩ := fld_of_sub (N := a ⊔ N₀) H inferInstance fun g hg => by
    rw [Gal_sup] at hg
    exact ⟨hg.1, fin g hg.1 hg.2⟩
  have mem : ∀ g, g ∈ Gal b ↔ g ∈ Gal a ∧ χ g = 1 := fun g => by rw [e]; rfl
  exact ⟨b, fb, le_of_gal_le_gal fun g hg => ((mem g).1 hg).1, mem⟩

lemma cs_of {Y a b : Fld} {d : ℕ} (hd : d = 1 ∨ (d.Prime ∧ Odd d)) {χ : G → Multiplicative (ZMod d)}
    (hom : IsHom (Gal a) χ) (ab : a ≤ b) (hb : ∀ g, g ∈ Gal b ↔ g ∈ Gal a ∧ χ g = 1)
    (gen : ∃ s ∈ Gal a ⊓ Gal Y, χ s = Multiplicative.ofAdd 1) : Relation.ReflTransGen (OddPrimeCyclicStep Y) a b := by
  rcases hd with rfl | ⟨dp, od⟩
  · have : b = a := le_antisymm (le_of_gal_le_gal fun g hg => (hb g).2 ⟨hg, Subsingleton.elim (α := ZMod 1) _ _⟩) ab
    rw [this]
  · exact .single ⟨d, od, dp, ab, χ, hom, fun g hg => by simp [hb g, hg], gen⟩

lemma gen_pow {d : ℕ} [NeZero d] (a : Multiplicative (ZMod d)) :
    ∃ j : ℕ, (Multiplicative.ofAdd (1 : ZMod d)) ^ j = a := by
  refine ⟨(Multiplicative.toAdd a).val, ?_⟩
  rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

structure CharacterWithConjugationSign (F E : Fld) (δ : Prop) {A : Type} [CommGroup A] (χ : G → A) : Prop where
  hom : IsHom (Gal E) χ
  fin : ∃ N₀ : Fld, FiniteDimensional ℚ N₀ ∧ ∀ g ∈ Gal E, g ∈ Gal N₀ → χ g = 1
  real : ∀ c, GreenbergWilesCohomology.Conj c → χ c = 1
  cj : ∀ h ∈ Gal F, ∀ g ∈ Gal E, χ (h * g * h⁻¹) = if δ ∧ h ∉ Gal E then (χ g)⁻¹ else χ g

lemma CharacterWithConjugationSign.cj1 {F E : Fld} {δ : Prop} {A : Type} [CommGroup A] {χ : G → A} (c : CharacterWithConjugationSign F E δ χ) {h g : G}
    (hh : h ∈ Gal F) (hg : g ∈ Gal E) (e : χ g = 1) : χ (h * g * h⁻¹) = 1 := by
  rw [c.cj h hh g hg, e]; simp

theorem pre_of {F Y E : Fld} {e b d : ℕ} {δ₁ δ₂ δ₃ : Prop} {χ₁ : G → Multiplicative (ZMod e)}
    {χ₂ : G → Multiplicative (ZMod b)} {χ₃ : G → Multiplicative (ZMod d)} (fE : FiniteDimensional ℚ E)
    (trE : TR E) (gE : GalOver F E) (he : e = 1 ∨ (e.Prime ∧ Odd e)) (hb : b = 1 ∨ (b.Prime ∧ Odd b))
    (hd : d = 1 ∨ (d.Prime ∧ Odd d)) (c₁ : CharacterWithConjugationSign F E δ₁ χ₁) (c₂ : CharacterWithConjugationSign F E δ₂ χ₂) (c₃ : CharacterWithConjugationSign F E δ₃ χ₃)
    (s₁ : ∃ s ∈ Gal E ⊓ Gal Y, χ₁ s = Multiplicative.ofAdd 1 ∧ χ₂ s = 1 ∧ χ₃ s = 1)
    (s₂ : ∃ s ∈ Gal E ⊓ Gal Y, χ₁ s = 1 ∧ χ₂ s = Multiplicative.ofAdd 1 ∧ χ₃ s = 1)
    (s₃ : ∃ s ∈ Gal E ⊓ Gal Y, χ₁ s = 1 ∧ χ₂ s = 1 ∧ χ₃ s = Multiplicative.ofAdd 1)
    (two : E = F ∨ ∃ r ∈ Gal F ⊓ Gal Y, r ∉ Gal E ∧ r * r ∈ Gal E ∧ χ₁ (r * r) = 1 ∧ χ₂ (r * r) = 1 ∧ χ₃ (r * r) = 1 ∧
      ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E) :
    ∃ N M₀ : Fld, Pre F Y E N M₀ (fun g => (χ₁ g, χ₂ g, χ₃ g)) := by
  obtain ⟨A₁, fA₁, hA₁⟩ := c₁.fin
  obtain ⟨A₂, fA₂, hA₂⟩ := c₂.fin
  obtain ⟨A₃, fA₃, hA₃⟩ := c₃.fin
  obtain ⟨N₁, f₁, l₁, m₁⟩ := exists_field_cut_out_by_character fE fA₁ c₁.hom hA₁
  have g₁ : Gal N₁ ≤ Gal E := Gal_anti l₁
  obtain ⟨N₂, f₂, l₂, m₂⟩ := exists_field_cut_out_by_character f₁ fA₂ (fun x hx y hy => c₂.hom x (g₁ hx) y (g₁ hy))
    (fun g hg => hA₂ g (g₁ hg))
  have g₂ : Gal N₂ ≤ Gal N₁ := Gal_anti l₂
  obtain ⟨N, fN, l₃, m₃⟩ := exists_field_cut_out_by_character f₂ fA₃ (fun x hx y hy => c₃.hom x (g₁ (g₂ hx)) y (g₁ (g₂ hy)))
    (fun g hg => hA₃ g (g₁ (g₂ hg)))
  have g₃ : Gal N ≤ Gal N₂ := Gal_anti l₃
  have mN : ∀ g, g ∈ Gal N ↔ g ∈ Gal E ∧ χ₁ g = 1 ∧ χ₂ g = 1 ∧ χ₃ g = 1 := fun g => by
    rw [m₃, m₂, m₁]; tauto
  have EN : E ≤ N := l₁.trans (l₂.trans l₃)
  have FE := gE.1
  have gFE : Gal E ≤ Gal F := Gal_anti FE
  have galN : GalOver F N := ⟨FE.trans EN, fun g hg h hh => by
    obtain ⟨a, b', c', d'⟩ := (mN h).1 hh
    exact (mN _).2 ⟨gE.2 g hg h a, c₁.cj1 hg a b', c₂.cj1 hg a c', c₃.cj1 hg a d'⟩⟩
  have trN : TR N := tr_of fN fun c hc =>
    (mN c).2 ⟨tr_conj trE hc, c₁.real c hc, c₂.real c hc, c₃.real c hc⟩
  have hom : IsHom (Gal E) fun g => (χ₁ g, χ₂ g, χ₃ g) := fun x hx y hy => by
    simp only [c₁.hom x hx y hy, c₂.hom x hx y hy, c₃.hom x hx y hy]; rfl
  have ker : ∀ g ∈ Gal E, (χ₁ g, χ₂ g, χ₃ g) = 1 ↔ g ∈ Gal N := fun g hg => by
    rw [mN g]
    simp [hg, Prod.ext_iff]
  have NZ : ∀ {n : ℕ}, (n = 1 ∨ (n.Prime ∧ Odd n)) → NeZero n := fun h => ⟨by
    rcases h with rfl | h
    · exact one_ne_zero
    · exact h.1.ne_zero⟩
  have := NZ he
  have := NZ hb
  have := NZ hd
  obtain ⟨t₁, ht₁, a₁, a₂, a₃⟩ := s₁
  obtain ⟨t₂, ht₂, b₁, b₂, b₃⟩ := s₂
  obtain ⟨t₃, ht₃, d₁, d₂, d₃⟩ := s₃
  have sur : ∀ a : Multiplicative (ZMod e) × Multiplicative (ZMod b) × Multiplicative (ZMod d),
      ∃ g ∈ Gal E ⊓ Gal Y, (χ₁ g, χ₂ g, χ₃ g) = a := fun ⟨x, y, z⟩ => by
    obtain ⟨i, rfl⟩ := gen_pow x
    obtain ⟨j, rfl⟩ := gen_pow y
    obtain ⟨k, rfl⟩ := gen_pow z
    refine ⟨t₁ ^ i * t₂ ^ j * t₃ ^ k, mul_mem (mul_mem (pow_mem ht₁ i) (pow_mem ht₂ j)) (pow_mem ht₃ k), ?_⟩
    have e₁ : t₁ ∈ Gal E := ht₁.1
    have e₂ : t₂ ∈ Gal E := ht₂.1
    have e₃ : t₃ ∈ Gal E := ht₃.1
    have ev : ∀ {A : Type} [CommGroup A] {χ : G → A}, IsHom (Gal E) χ →
        χ (t₁ ^ i * t₂ ^ j * t₃ ^ k) = χ t₁ ^ i * χ t₂ ^ j * χ t₃ ^ k := fun h => by
      rw [h _ (mul_mem (pow_mem e₁ i) (pow_mem e₂ j)) _ (pow_mem e₃ k), h _ (pow_mem e₁ i) _ (pow_mem e₂ j),
        ke.hom_pow h e₁, ke.hom_pow h e₂, ke.hom_pow h e₃]
    rw [ev c₁.hom, ev c₂.hom, ev c₃.hom, a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃]
    simp
  have tow : Relation.ReflTransGen (OddPrimeCyclicStep Y) E N := by
    refine (cs_of he c₁.hom l₁ m₁ ⟨t₁, ht₁, a₁⟩).trans ((cs_of hb (fun x hx y hy => c₂.hom x (g₁ hx) y (g₁ hy))
      l₂ m₂ ⟨t₂, ⟨(m₁ t₂).2 ⟨ht₂.1, b₁⟩, ht₂.2⟩, b₂⟩).trans (cs_of hd
      (fun x hx y hy => c₃.hom x (g₁ (g₂ hx)) y (g₁ (g₂ hy))) l₃ m₃
      ⟨t₃, ⟨(m₂ t₃).2 ⟨(m₁ t₃).2 ⟨ht₃.1, d₁⟩, d₂⟩, ht₃.2⟩, d₃⟩))
  rcases two with rfl | ⟨r, hr, rn, r2E, r1, r2, r3, tw⟩
  · exact ⟨N, N, trN, galN, le_rfl, EN, le_rfl, EN, hom, ker, sur, tow,
      (inf_eq_left.2 (Gal_anti EN)).symm, .inl ⟨rfl, rfl⟩⟩
  have r2N : r * r ∈ Gal N := (mN _).2 ⟨r2E, r1, r2, r3⟩
  have rF : r ∈ Gal F := hr.1
  have cn : ∀ x ∈ Gal N, r⁻¹ * x * r ∈ Gal N := fun x hx => by
    simpa using galN.2 _ (inv_mem rF) x hx
  let H₂ : Subgroup G :=
    { carrier := {x | x ∈ Gal N ∨ r⁻¹ * x ∈ Gal N}
      one_mem' := .inl (one_mem _)
      mul_mem' := fun {x y} hx hy => by
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact .inl (mul_mem hx hy)
        · refine .inr ?_
          have := mul_mem (cn x hx) hy
          simpa [mul_assoc] using this
        · refine .inr ?_
          have := mul_mem hx hy
          simpa [mul_assoc] using this
        · refine .inl ?_
          have := mul_mem (mul_mem r2N (cn _ hx)) hy
          simpa [mul_assoc] using this
      inv_mem' := fun {x} hx => by
        rcases hx with hx | hx
        · exact .inl (inv_mem hx)
        · refine .inr ?_
          have := mul_mem (cn _ (inv_mem hx)) (inv_mem r2N)
          simpa [mul_assoc] using this }
  obtain ⟨M₀, fM, eM⟩ := fld_of_sub (N := N) H₂ fN fun x hx => .inl hx
  have mM : ∀ x, x ∈ Gal M₀ ↔ x ∈ Gal N ∨ r⁻¹ * x ∈ Gal N := fun x => by rw [eM]; rfl
  have gNF : Gal N ≤ Gal F := Gal_anti (FE.trans EN)
  have gNE : Gal N ≤ Gal E := Gal_anti EN
  refine ⟨N, M₀, trN, galN, FE, EN, le_of_gal_le_gal fun x hx => (mM x).2 (.inl hx), le_of_gal_le_gal fun x hx => ?_, hom, ker, sur, tow,
    ?_, .inr ⟨r, ⟨(mM r).2 (.inr (by simp [one_mem])), hr.2⟩, rn, tw⟩⟩
  · rcases (mM x).1 hx with h | h
    · exact gNF h
    · simpa using mul_mem rF (gNF h)
  · ext x
    refine ⟨fun h => ⟨(mM x).2 (.inl h), gNE h⟩, fun h => ?_⟩
    rcases (mM x).1 h.1 with q | q
    · exact q
    · have h2 : x ∈ Gal E := h.2
      exact absurd (by simpa using mul_mem h2 (inv_mem (gNE q))) rn
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
open PolarisedDeformation.mh1 PolarisedDeformation.hf WeilDeligneTheory

structure InertiaFrobeniusShape (F : Fld) (P : Ideal Zb) {A₁ A₂ : Type} [CommGroup A₁] [CommGroup A₂] (Θ : G → A₁ × A₂) : Prop where
  ex : ∃ φ i : G, IsFrob F P φ ∧ i ∈ Ine P ⊓ Gal F ∧ (Θ φ).1 = 1 ∧ (Θ i).2 = 1 ∧
    (∀ a, ∃ j : ℕ, (Θ φ).2 ^ j = a) ∧ ∀ a, ∃ j : ℕ, (Θ i).1 ^ j = a
  ine : ∀ g ∈ Ine P ⊓ Gal F, (Θ g).2 = 1

section
variable {F E N : Fld} {P : Ideal Zb} {A₁ A₂ : Type} [CommGroup A₁] [CommGroup A₂] {Θ : G → A₁ × A₂}
  [Finite A₁] [Finite A₂]
lemma pw {A : Type} [CommGroup A] [Finite A] {w : A} (h : ∀ a, ∃ j : ℕ, w ^ j = a) : orderOf w = Nat.card A :=
  orderOf_eq_card_of_forall_mem_zpowers fun a => by
    obtain ⟨j, rfl⟩ := h a
    exact Subgroup.npow_mem_zpowers w j

variable [FiniteDimensional ℚ F] [FiniteDimensional ℚ N] [P.IsMaximal]
theorem InertiaFrobeniusShape.sur (h : InertiaFrobeniusShape F P Θ) (hΘ : IsHom (loc F P) Θ) (a : A₁ × A₂) : ∃ g ∈ loc F P, Θ g = a := by
  obtain ⟨φ, i, hφ, hi, e1, e2, s2, s1⟩ := h.ex
  obtain ⟨j₁, h₁⟩ := s1 a.1
  obtain ⟨j₂, h₂⟩ := s2 a.2
  have iL : i ∈ loc F P := ⟨Ine_le_Dec P hi.1, hi.2⟩
  have fL := frob_loc hφ
  refine ⟨i ^ j₁ * φ ^ j₂, mul_mem (pow_mem iL _) (pow_mem fL _), ?_⟩
  rw [hΘ _ (pow_mem iL _) _ (pow_mem fL _), ke.hom_pow hΘ iL, ke.hom_pow hΘ fL]
  refine Prod.ext ?_ ?_
  · simp [e1, h₁]
  · simp [e2, h₂]

theorem InertiaFrobeniusShape.qq (h : InertiaFrobeniusShape F P Θ) (hΘ : IsHom (loc F P) Θ) (FN : F ≤ N)
    (ker : ∀ g ∈ loc F P, Θ g = 1 ↔ g ∈ Gal N) : GaloisComparison.qq N P = GaloisComparison.qq F P ^ Nat.card A₂ := by
  obtain ⟨φ, i, hφ, hi, e1, e2, s2, s1⟩ := h.ex
  have fL := frob_loc hφ
  have ow := pw s2
  have f0 : 0 < Nat.card A₂ := Nat.card_pos
  have q1 := one_lt_residueCard₁₃ F P
  refine le_antisymm ?_ ?_
  · have m : φ ^ Nat.card A₂ ∈ Gal N := (ker _ (pow_mem fL _)).1 (by
      rw [ke.hom_pow hΘ fL]
      refine Prod.ext ?_ ?_
      · simp [e1]
      · simp only [Prod.pow_snd, Prod.snd_one]
        rw [← ow, pow_orderOf_eq_one])
    exact ke.qq_le_of_smul_sub_pow_mem m (ke.frob_pow hφ _) (Nat.one_lt_pow f0.ne' q1)
  · obtain ⟨f', p', hf'⟩ := exists_residueCard_eq_pow₃ FN P
    obtain ⟨ψ, hψ⟩ := ex_frob N P
    have hd := isDeg_sub FN hf' (frob_iff.1 hψ)
    have i1 := (isDeg_iff hφ).1 hd
    simp only [mul_one, zpow_natCast] at i1
    have i2 := h.ine _ i1
    have ψL : ψ ∈ loc F P := ⟨(frob_loc hψ).1, Gal_anti FN hψ.1⟩
    rw [th_div hΘ (pow_mem fL _) ψL, (ker ψ ψL).2 hψ.1, mul_one, ke.hom_pow hΘ fL] at i2
    have i3 : (Θ φ).2 ^ f' = 1 := by simpa using i2
    have dv := orderOf_dvd_of_pow_eq_one i3
    rw [ow] at dv
    rw [hf']
    exact Nat.pow_le_pow_right (by omega) (Nat.le_of_dvd p' dv)

theorem InertiaFrobeniusShape.rel (h : InertiaFrobeniusShape F P Θ) (hΘ : IsHom (loc F P) Θ) (FN : F ≤ N)
    (ker : ∀ g ∈ loc F P, Θ g = 1 ↔ g ∈ Gal N) :
    (Ine P ⊓ Gal N).relIndex (Ine P ⊓ Gal F) = Nat.card A₁ := by
  obtain ⟨φ, i, hφ, hi, e1, e2, s2, s1⟩ := h.ex
  have JL : Ine P ⊓ Gal F ≤ loc F P := inf_le_inf_right _ (Ine_le_Dec P)
  let f : (Ine P ⊓ Gal F : Subgroup G) →* A₁ := MonoidHom.mk' (fun g => (Θ g).1) fun a b => by
    have := hΘ a (JL a.2) b (JL b.2)
    simp only [Subgroup.coe_mul, this, Prod.fst_mul]
  have hs : Function.Surjective f := fun a => by
    obtain ⟨j, hj⟩ := s1 a
    refine ⟨⟨i ^ j, pow_mem hi j⟩, ?_⟩
    change (Θ (i ^ j)).1 = a
    rw [ke.hom_pow hΘ (JL hi)]
    simpa using hj
  have ek : f.ker = (Ine P ⊓ Gal N).subgroupOf (Ine P ⊓ Gal F) := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    change (Θ g).1 = 1 ↔ _
    have h2 := h.ine g g.2
    refine ⟨fun z => ⟨g.2.1, (ker g (JL g.2)).1 (Prod.ext z h2)⟩, fun z => ?_⟩
    rw [(ker g (JL g.2)).2 z.2]; rfl
  rw [Subgroup.relIndex, ← ek, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]

omit [FiniteDimensional ℚ N] [Finite A₁] [Finite A₂] [P.IsMaximal] in
theorem InertiaFrobeniusShape.conj {Q : Ideal Zb} [Q.IsMaximal] {h : G} (l : InertiaFrobeniusShape F Q Θ) (hh : h ∈ Gal F) (ι₁ : A₁ →* A₁) (ι₂ : A₂ →* A₂)
    (i₁ : ∀ a, ι₁ (ι₁ a) = a) (i₂ : ∀ a, ι₂ (ι₂ a) = a) (hE : loc F Q ≤ Gal E)
    (hc : ∀ g ∈ Gal E, Θ (h * g * h⁻¹) = (ι₁ (Θ g).1, ι₂ (Θ g).2)) : InertiaFrobeniusShape F (h • Q) Θ := by
  obtain ⟨⟨φ, i, hφ, hi, e1, e2, s2, s1⟩, ine⟩ := l
  have mh : (h • Q).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb h)
  have cI : ∀ g ∈ Ine (h • Q) ⊓ Gal F, h⁻¹ * g * h ∈ Ine Q ⊓ Gal F := fun g hg =>
    isDeg_zero.1 (isDeg_smul hh |>.1 (isDeg_zero.2 hg))
  have bI : ∀ g ∈ Ine Q ⊓ Gal F, h * g * h⁻¹ ∈ Ine (h • Q) ⊓ Gal F := fun g hg =>
    isDeg_zero.1 ((isDeg_smul hh).2 (by simpa [mul_assoc] using isDeg_zero.2 hg))
  have JL : Ine Q ⊓ Gal F ≤ Gal E := fun g hg => hE ⟨Ine_le_Dec Q hg.1, hg.2⟩
  have φE : φ ∈ Gal E := hE (frob_loc hφ)
  have iE := JL hi
  refine ⟨⟨h * φ * h⁻¹, h * i * h⁻¹, frob_iff.2 ((isDeg_smul hh).2 (by simpa [mul_assoc] using frob_iff.1 hφ)),
    bI i hi, ?_, ?_, fun a => ?_, fun a => ?_⟩, fun g hg => ?_⟩
  · rw [hc _ φE]; simp [e1]
  · rw [hc _ iE]; simp [e2]
  · obtain ⟨j, hj⟩ := s2 (ι₂ a)
    refine ⟨j, ?_⟩
    rw [hc _ φE]
    change (ι₂ _) ^ j = a
    rw [← map_pow, hj, i₂]
  · obtain ⟨j, hj⟩ := s1 (ι₁ a)
    refine ⟨j, ?_⟩
    rw [hc _ iE]
    change (ι₁ _) ^ j = a
    rw [← map_pow, hj, i₁]
  · have h₀ := cI g hg
    have e := ine _ h₀
    rw [show g = h * (h⁻¹ * g * h) * h⁻¹ by group, hc _ (JL h₀)]
    simp [e]
end
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
open PolarisedDeformation.mh1 PolarisedDeformation.hf WeilDeligneTheory

theorem cmCyc {F E : Fld} (tF : TR F) (FE : F ≤ E) {d : ℕ} (hd : d = 1 ∨ d.Prime) (T : Finset (Ideal Zb))
    (hT : GreenbergWilesCohomology.Reps F T) (ψ : ∀ Q : Ideal Zb, loc F Q →* Multiplicative (ZMod d)) (Mψ : Ideal Zb → Fld)
    (fM : ∀ Q, FiniteDimensional ℚ (Mψ Q)) (h : ∀ Q ∈ T, ∀ g : loc F Q, (g : G) ∈ Gal (Mψ Q) → ψ Q g = 1) :
    ∃ χ : G → Multiplicative (ZMod d), CharacterWithConjugationSign F E False χ ∧ ∀ Q ∈ T, ∀ g : loc F Q, χ g = ψ Q g := by
  rcases hd with rfl | hr
  · have ss : ∀ x y : Multiplicative (ZMod 1), x = y := fun x y => Subsingleton.elim (α := ZMod 1) x y
    exact ⟨fun _ => 1, ⟨fun _ _ _ _ => ss _ _, ⟨⊥, inferInstance, fun _ _ _ => ss _ _⟩, fun _ _ => ss _ _,
      fun _ _ _ _ => ss _ _⟩, fun _ _ _ => ss _ _⟩
  have := tF.1
  have := nf F
  obtain ⟨ξ, N, fN, a, b, c⟩ := grunwald_character_trivial_at_real_places F hr T hT ψ Mψ fM h
  let χ : G → Multiplicative (ZMod d) := fun g => if m : g ∈ Gal F then ξ ⟨g, m⟩ else 1
  have ev : ∀ g (m : g ∈ Gal F), χ g = ξ ⟨g, m⟩ := fun g m => dif_pos m
  have gF : Gal E ≤ Gal F := Gal_anti FE
  refine ⟨χ, ⟨fun x hx y hy => ?_, ⟨N, fN, fun g hg hn => ?_⟩, fun c' hc => ?_, fun h' hh g hg => ?_⟩,
    fun Q hQ g => ?_⟩
  · rw [ev x (gF hx), ev y (gF hy), ev _ (mul_mem (gF hx) (gF hy)), ← map_mul]; rfl
  · rw [ev g (gF hg)]; exact a _ hn
  · obtain ⟨φ, hφ⟩ := hc
    have m := tr_conj tF ⟨φ, hφ⟩
    rw [ev c' m]; exact b φ ⟨c', m⟩ hφ
  · rw [if_neg (by simp), ev g (gF hg), ev _ (mul_mem (mul_mem hh (gF hg)) (inv_mem hh))]
    have : (⟨h' * g * h'⁻¹, mul_mem (mul_mem hh (gF hg)) (inv_mem hh)⟩ : Gal F) =
      ⟨h', hh⟩ * ⟨g, gF hg⟩ * ⟨h', hh⟩⁻¹ := rfl
    rw [this, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
  · rw [ev g g.2.2]; exact c Q hQ g
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
open PolarisedDeformation.mh1 PolarisedDeformation.hf WeilDeligneTheory

lemma conj_conj {c τ : G} (hc : GreenbergWilesCohomology.Conj c) : GreenbergWilesCohomology.Conj (τ * c * τ⁻¹) := by
  obtain ⟨φ, hφ⟩ := hc
  refine ⟨φ.comp ((τ⁻¹ : G) : Qb →+* Qb), fun x => ?_⟩
  change φ ((τ⁻¹ : G) ((τ * c * τ⁻¹ : G) x)) = (starRingEnd ℂ) (φ ((τ⁻¹ : G) x))
  rw [← hφ, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, show τ⁻¹ * (τ * c * τ⁻¹) = c * τ⁻¹ by group]

lemma reps_E {F E : Fld} {τ : G} (FE : F ≤ E) (hτ : τ ∈ Gal F) (nτ : τ ∉ Gal E) {T : Finset (Ideal Zb)}
    (hT : GreenbergWilesCohomology.Reps F T) (sp : ∀ Q ∈ T, loc F Q ≤ Gal E) (gE : GalOver F E) :
    GreenbergWilesCohomology.Reps E (T ∪ T.image (τ • ·)) ∧ ∀ Q ∈ T, τ • Q ∉ T := by
  have gF : Gal E ≤ Gal F := Gal_anti FE
  have sF : ∀ {P P'}, Same E P P' → Same F P P' := fun ⟨g, hg, e⟩ => ⟨g, gF hg, e⟩
  have st : ∀ {P P' : Ideal Zb}, Same F P P' → Same F P' P := fun {P P'} ⟨g, hg, e⟩ =>
    ⟨g⁻¹, inv_mem hg, by rw [e, inv_smul_smul]⟩
  have no : ∀ Q ∈ T, ∀ h ∈ Gal E, τ • Q ≠ h • Q := fun Q hQ h hh e => nτ (by
    have m0 : h⁻¹ * τ ∈ Gal F := mul_mem (inv_mem (gF hh)) hτ
    have m : h⁻¹ * τ ∈ loc F Q := ⟨MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, e, inv_smul_smul]), m0⟩
    simpa using mul_mem hh (sp Q hQ m))
  have nT : ∀ Q ∈ T, τ • Q ∉ T := fun Q hQ m => by
    have := hT.2 Q hQ _ m ⟨τ, hτ, rfl⟩
    exact no Q hQ 1 (one_mem _) (by rw [one_smul, ← this])
  have mx : ∀ P ∈ T ∪ T.image (τ • ·), P.IsMaximal := fun P hP => by
    rcases Finset.mem_union.1 hP with h | h
    · exact hT.1 P h
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 h
      have := hT.1 Q hQ
      exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb τ)
  have cross : ∀ Q ∈ T, ∀ Q' ∈ T, ¬ Same E Q (τ • Q') := fun Q hQ Q' hQ' ⟨h, hh, e⟩ => by
    have : Q = Q' := hT.2 Q hQ Q' hQ' ⟨τ⁻¹ * h, mul_mem (inv_mem hτ) (gF hh), by
      rw [mul_smul, ← e, inv_smul_smul]⟩
    subst this
    exact no Q hQ h hh e
  refine ⟨⟨mx, fun P hP P' hP' hs => ?_⟩, nT⟩
  rcases Finset.mem_union.1 hP with h | h <;> rcases Finset.mem_union.1 hP' with h' | h'
  · exact hT.2 P h P' h' (sF hs)
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 h'
    exact absurd hs (cross P h Q hQ)
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨g, hg, e⟩ := hs
    exact absurd ⟨g⁻¹, inv_mem hg, by rw [e, inv_smul_smul]⟩ (cross P' h' Q hQ)
  · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 h'
    obtain ⟨g, hg, e⟩ := hs
    have : Q = Q' := hT.2 Q hQ Q' hQ' ⟨τ⁻¹ * g * τ, mul_mem (mul_mem (inv_mem hτ) (gF hg)) hτ, by
      simp only [mul_smul]
      rw [← e, inv_smul_smul]⟩
    rw [this]

theorem exists_anticyclotomic_character {F E : Fld} (trE : TR E) (gE : GalOver F E) {τ : G} (hτ : τ ∈ Gal F) (nτ : τ ∉ Gal E)
    (two : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E) {d : ℕ} (hr : d.Prime)
    (T : Finset (Ideal Zb)) (hT : GreenbergWilesCohomology.Reps F T) (sp : ∀ Q ∈ T, loc F Q ≤ Gal E)
    (ψ : ∀ Q : Ideal Zb, loc F Q →* Multiplicative (ZMod d)) (Mψ : Ideal Zb → Fld)
    (fM : ∀ Q, FiniteDimensional ℚ (Mψ Q)) (h : ∀ Q ∈ T, ∀ g : loc F Q, (g : G) ∈ Gal (Mψ Q) → ψ Q g = 1) :
    ∃ χ : G → Multiplicative (ZMod d), CharacterWithConjugationSign F E True χ ∧ ∀ Q ∈ T, ∀ g : loc F Q, χ g = ψ Q g := by
  have FE := gE.1
  have gF : Gal E ≤ Gal F := Gal_anti FE
  have := trE.1
  have := nf E
  obtain ⟨rT, nT⟩ := reps_E FE hτ nτ hT sp gE
  let lEF : ∀ Q, loc E Q ≤ loc F Q := fun Q => inf_le_inf_left _ gF
  let ψ' : ∀ Q : Ideal Zb, loc E Q →* Multiplicative (ZMod d) := fun Q =>
    if Q ∈ T then (ψ Q).comp (Subgroup.inclusion (lEF Q)) else 1
  have e1 : ∀ Q ∈ T, ∀ g : loc E Q, ψ' Q g = ψ Q ⟨g, lEF Q g.2⟩ := fun Q hQ g => by
    simp only [ψ', if_pos hQ]; rfl
  have e2 : ∀ Q, Q ∉ T → ∀ g : loc E Q, ψ' Q g = 1 := fun Q hQ g => by simp only [ψ', if_neg hQ]; rfl
  obtain ⟨ξ, N, fN, a, b, c⟩ := grunwald_character_trivial_at_real_places E hr _ rT ψ' Mψ fM fun Q hQ g hg => by
    by_cases m : Q ∈ T
    · rw [e1 Q m]; exact h Q m _ hg
    · exact e2 Q m g
  let ξ' : G → Multiplicative (ZMod d) := fun g => if m : g ∈ Gal E then ξ ⟨g, m⟩ else 1
  have ev : ∀ g (m : g ∈ Gal E), ξ' g = ξ ⟨g, m⟩ := fun g m => dif_pos m
  have hx : IsHom (Gal E) ξ' := fun x hx y hy => by
    rw [ev x hx, ev y hy, ev _ (mul_mem hx hy), ← map_mul]; rfl
  have cE : ∀ {t : G}, t ∈ Gal F → ∀ g ∈ Gal E, t * g * t⁻¹ ∈ Gal E := fun ht g hg => gE.2 _ ht g hg
  have ab : ∀ t ∈ Gal E, ∀ y ∈ Gal E, ξ' (t * y * t⁻¹) = ξ' y := fun t ht y hy => by
    rw [hx _ (mul_mem ht hy) _ (inv_mem ht), hx _ ht _ hy, th_inv hx ht, mul_comm (ξ' t), mul_inv_cancel_right]
  let χ : G → Multiplicative (ZMod d) := fun g => ξ' g * (ξ' (τ * g * τ⁻¹))⁻¹
  have r1 : ∀ c', GreenbergWilesCohomology.Conj c' → ξ' c' = 1 := fun c' hc => by
    have m := tr_conj trE hc
    obtain ⟨φ, hφ⟩ := hc
    rw [ev c' m]; exact b φ ⟨c', m⟩ hφ
  refine ⟨χ, ⟨fun x hx' y hy => ?_, ?_, fun c' hc => ?_, fun h' hh g hg => ?_⟩, fun Q hQ g => ?_⟩
  · simp only [χ]
    rw [show τ * (x * y) * τ⁻¹ = (τ * x * τ⁻¹) * (τ * y * τ⁻¹) by group, hx x hx' y hy,
      hx _ (cE hτ x hx') _ (cE hτ y hy), mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · obtain ⟨N₂, fN₂, le, nm⟩ := exists_normal N
    refine ⟨N₂, fN₂, fun g hg hn => ?_⟩
    have v1 : ξ' g = 1 := by rw [ev g hg]; exact a _ (Gal_anti le hn)
    have v2 : ξ' (τ * g * τ⁻¹) = 1 := by
      rw [ev _ (cE hτ g hg)]; exact a _ (Gal_anti le (nm τ g hn))
    simp only [χ, v1, v2, inv_one, mul_one]
  · simp only [χ, r1 c' hc, r1 _ (conj_conj hc), inv_one, mul_one]
  · by_cases m : h' ∈ Gal E
    · rw [if_neg (by simp [m])]
      simp only [χ]
      rw [ab h' m g hg, show τ * (h' * g * h'⁻¹) * τ⁻¹ = (τ * h' * τ⁻¹) * (τ * g * τ⁻¹) * (τ * h' * τ⁻¹)⁻¹ by group,
        ab _ (cE hτ h' m) _ (cE hτ g hg)]
    · rw [if_pos ⟨trivial, m⟩]
      have ti : τ⁻¹ ∉ Gal E := fun z => nτ (by simpa using inv_mem z)
      have t1 : τ⁻¹ * h' ∈ Gal E := two _ (inv_mem hτ) _ hh ti m
      have y1 : (τ⁻¹ * h') * g * (τ⁻¹ * h')⁻¹ ∈ Gal E := mul_mem (mul_mem t1 hg) (inv_mem t1)
      have hy := ab _ t1 g hg
      have hy2 : ξ' (τ * ((τ⁻¹ * h') * g * (τ⁻¹ * h')⁻¹) * τ⁻¹) = ξ' (τ * g * τ⁻¹) := by
        rw [show τ * ((τ⁻¹ * h') * g * (τ⁻¹ * h')⁻¹) * τ⁻¹ =
          (τ * (τ⁻¹ * h') * τ⁻¹) * (τ * g * τ⁻¹) * (τ * (τ⁻¹ * h') * τ⁻¹)⁻¹ by group]
        exact ab _ (cE hτ _ t1) _ (cE hτ g hg)
      have e : h' * g * h'⁻¹ = τ * ((τ⁻¹ * h') * g * (τ⁻¹ * h')⁻¹) * τ⁻¹ := by group
      have τ2 : τ * τ ∈ Gal E := two τ hτ τ hτ nτ nτ
      have hy3 : ξ' (τ * (τ * ((τ⁻¹ * h') * g * (τ⁻¹ * h')⁻¹) * τ⁻¹) * τ⁻¹) = ξ' ((τ⁻¹ * h') * g * (τ⁻¹ * h')⁻¹) := by
        rw [show τ * (τ * ((τ⁻¹ * h') * g * (τ⁻¹ * h')⁻¹) * τ⁻¹) * τ⁻¹ =
          (τ * τ) * ((τ⁻¹ * h') * g * (τ⁻¹ * h')⁻¹) * (τ * τ)⁻¹ by group]
        exact ab _ τ2 _ y1
      simp only [χ]
      rw [e, hy3, hy, hy2, mul_inv, inv_inv, mul_comm]
  · have gE' : (g : G) ∈ Gal E := sp Q hQ g.2
    have gL : (g : G) ∈ loc E Q := ⟨g.2.1, gE'⟩
    have v1 : ξ' g = ψ Q g := by
      rw [ev _ gE', c Q (Finset.mem_union_left _ hQ) ⟨g, gL⟩, e1 Q hQ]
    have xD : τ * (g : G) * τ⁻¹ ∈ loc E (τ • Q) :=
      ⟨mem_Dec_smul.2 (by simpa [mul_assoc] using g.2.1), cE hτ _ gE'⟩
    have v2 : ξ' (τ * g * τ⁻¹) = 1 := by
      rw [ev _ (cE hτ _ gE'), c (τ • Q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ)) ⟨_, xD⟩,
        e2 _ (nT Q hQ)]
    simp only [χ, v1, v2, inv_one, mul_one]
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
open PolarisedDeformation.mh1 PolarisedDeformation.hf WeilDeligneTheory

lemma exAux {F W : Fld} (fF : FiniteDimensional ℚ F) (fW : FiniteDimensional ℚ W) (gW : GalOver F W)
    (B : Finset ℕ) : ∃ Q : Ideal Zb, Q.IsMaximal ∧ (∃ p : ℕ, p.Prime ∧ p ∉ B ∧ (p : Zb) ∈ Q) ∧
      loc F Q ≤ Gal W := by
  have := nf F
  obtain ⟨Q, mQ, o, ine, φ, hφ, e⟩ := chebotarev ClassFieldsTheory.chebotarev_holds₂ F W fW gW 1 (one_mem _) (B.filter Nat.Prime)
    (by simp +contextual)
  obtain ⟨p, pp, pQ⟩ := exists_prime_under Q
  refine ⟨Q, mQ, ⟨p, pp, fun m => o p (Finset.mem_filter.2 ⟨m, pp⟩) pQ, pQ⟩, fun g hg => ?_⟩
  have φW : φ ∈ Gal W := by simpa using inv_mem e
  obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc W gW.1 hφ hg.2 hg.1
  exact mul_mem (mul_mem (pow_mem φW j) (ine hi)) hn

lemma prime_eq {P : Ideal Zb} (mP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (a : (p : Zb) ∈ P) (b : (q : Zb) ∈ P) : p = q := by
  by_contra n
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 n)
  have e' := congrArg (Int.castRingHom Zb) e
  simp only [map_add, map_mul, map_natCast, map_one] at e'
  exact mP.ne_top ((Ideal.eq_top_iff_one _).2
    (e' ▸ P.add_mem (P.mul_mem_left _ a) (P.mul_mem_left _ b)))

lemma same_symm {F : Fld} {P P' : Ideal Zb} (h : Same F P P') : Same F P' P := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨g⁻¹, inv_mem hg, by rw [e, inv_smul_smul]⟩

lemma ne_of_off {P Q : Ideal Zb} {B : Finset ℕ} (mP : P.IsMaximal) (hB : ¬ Off B P) {p : ℕ} (pp : p.Prime)
    (pB : p ∉ B) (pQ : (p : Zb) ∈ Q) {F : Fld} : ¬ Same F Q P := fun s => by
  have h2 := s.nat pQ
  apply hB
  intro p₀ m₀ pr₀ mem
  exact pB (prime_eq mP pp pr₀ h2 mem ▸ m₀)

lemma reps_insert {F : Fld} {T : Finset (Ideal Zb)} {B : Finset ℕ} (hT : GreenbergWilesCohomology.Reps F T) (hB : ∀ P ∈ T, ¬ Off B P)
    {Q : Ideal Zb} (mQ : Q.IsMaximal) {p : ℕ} (pp : p.Prime) (pB : p ∉ B) (pQ : (p : Zb) ∈ Q) :
    GreenbergWilesCohomology.Reps F (insert Q T) ∧ ∀ P ∈ insert Q T, ¬ Off (insert p B) P := by
  refine ⟨⟨fun P hP => ?_, fun P hP P' hP' s => ?_⟩, fun P hP o => ?_⟩
  · rcases Finset.mem_insert.1 hP with rfl | h
    · exact mQ
    · exact hT.1 P h
  · rcases Finset.mem_insert.1 hP with rfl | h <;> rcases Finset.mem_insert.1 hP' with rfl | h'
    · rfl
    · exact absurd s (ne_of_off (hT.1 _ h') (hB _ h') pp pB pQ)
    · exact absurd (same_symm s) (ne_of_off (hT.1 _ h) (hB _ h) pp pB pQ)
    · exact hT.2 P h P' h' s
  · rcases Finset.mem_insert.1 hP with rfl | h
    · exact o p (Finset.mem_insert_self _ _) pp pQ
    · exact hB P h fun q hq => o q (Finset.mem_insert_of_mem hq)

lemma decomposition_smul_le_gal_of_galOver {F E : Fld} (gE : GalOver F E) {h : G} (hh : h ∈ Gal F) {Q : Ideal Zb} (s : loc F Q ≤ Gal E) :
    loc F (h • Q) ≤ Gal E := fun y hy => by
  have y2 : y ∈ Gal F := hy.2
  have y3 : h⁻¹ * y * h ∈ Gal F := mul_mem (mul_mem (inv_mem hh) y2) hh
  have m : h⁻¹ * y * h ∈ loc F Q := ⟨mem_Dec_smul.1 hy.1, y3⟩
  simpa [mul_assoc] using gE.2 h hh _ (s m)

lemma nz2 : ∀ x : Multiplicative (ZMod 2), x ≠ 1 → x = Multiplicative.ofAdd 1 := by decide
lemma o2 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
lemma o2' : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide

theorem exE {F Y : Fld} (tF : TR F) (fY : FiniteDimensional ℚ Y) (gY : GalOver F Y) {T₀ : Finset (Ideal Zb)}
    (hT : GreenbergWilesCohomology.Reps F T₀) {B : Finset ℕ} (hB : ∀ P ∈ T₀, ¬ Off B P) :
    ∃ E : Fld, FiniteDimensional ℚ E ∧ TR E ∧ GalOver F E ∧ (∀ P ∈ T₀, loc F P ≤ Gal E) ∧
      ∃ r ∈ Gal F ⊓ Gal Y, r ∉ Gal E ∧
        ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E := by
  have fF := tF.1
  obtain ⟨Q₀, m₀, ⟨p, pp, pB, pQ⟩, l₀⟩ := exAux fF fY gY B
  obtain ⟨φ, fr, cU, -⟩ := locCh ClassFieldsTheory.classFieldTheory_of_reciprocity (ptP F fF Q₀ m₀)
  obtain ⟨ψ₀, ⟨N₀, fN₀, k₀⟩, -, t₀⟩ := cU 2 two_pos
  have spec : ∀ Q : Ideal Zb, ∃ (ψ : loc F Q →* Multiplicative (ZMod 2)) (M : Fld), FiniteDimensional ℚ M ∧
      (∀ g : loc F Q, (g : G) ∈ Gal M → ψ g = 1) ∧ (Q ≠ Q₀ → ∀ g, ψ g = 1) ∧
      (Q = Q₀ → ∀ g : loc F Q, (g : G) = φ → ψ g = Multiplicative.ofAdd 1) := fun Q => by
    by_cases e : Q = Q₀
    · subst e
      exact ⟨ψ₀, N₀, fN₀, k₀, fun n => absurd rfl n, fun _ => t₀⟩
    · exact ⟨1, ⊥, inferInstance, fun _ _ => rfl, fun _ _ => rfl, fun n => absurd n e⟩
  choose ψ M f k u t using spec
  obtain ⟨rT, -⟩ := reps_insert hT hB m₀ pp pB pQ
  obtain ⟨χ, c, lc⟩ := cmCyc tF le_rfl (.inr Nat.prime_two) (insert Q₀ T₀) rT ψ M f fun Q _ g hg => k Q g hg
  obtain ⟨N₁, fN₁, hN₁⟩ := c.fin
  obtain ⟨E, fE, FE, mE⟩ := exists_field_cut_out_by_character fF fN₁ c.hom hN₁
  have frL : φ ∈ loc F Q₀ := frob_loc fr
  have χφ : χ φ = Multiplicative.ofAdd 1 := by
    rw [lc Q₀ (Finset.mem_insert_self _ _) ⟨φ, frL⟩]
    exact t Q₀ rfl _ rfl
  refine ⟨E, fE, tr_of fE fun c' hc => (mE c').2 ⟨tr_conj tF hc, c.real c' hc⟩,
    ⟨FE, fun g hg h hh => (mE _).2 ⟨mul_mem (mul_mem hg ((mE h).1 hh).1) (inv_mem hg),
      c.cj1 hg ((mE h).1 hh).1 ((mE h).1 hh).2⟩⟩, fun P hP y hy => ?_, φ, ⟨fr.1, l₀ frL⟩, fun z => ?_,
    fun g hg h hh gn hn => ?_⟩
  · have n : P ≠ Q₀ := fun e => ne_of_off (F := F) (hT.1 P hP) (hB P hP) pp pB pQ (e ▸ ⟨1, one_mem _, by simp⟩)
    refine (mE y).2 ⟨hy.2, ?_⟩
    rw [lc P (Finset.mem_insert_of_mem hP) ⟨y, hy⟩]
    exact u P n _
  · exact o2' (χφ.symm.trans ((mE φ).1 z).2)
  · refine (mE _).2 ⟨mul_mem hg hh, ?_⟩
    have a1 : χ g = Multiplicative.ofAdd 1 := nz2 _ fun e => gn ((mE g).2 ⟨hg, e⟩)
    have a2 : χ h = Multiplicative.ofAdd 1 := nz2 _ fun e => hn ((mE h).2 ⟨hh, e⟩)
    rw [c.hom g hg h hh, a1, a2, o2]
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
open PolarisedDeformation.mh1 PolarisedDeformation.hf WeilDeligneTheory

def HasLocalCharacters (F : Fld) (Q : Ideal Zb) (φ : G) : Prop := IsFrob F Q φ ∧
  (∀ d : ℕ, 0 < d → ∃ ψ : loc F Q →* Multiplicative (ZMod d),
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : loc F Q, (g : G) ∈ Gal N → ψ g = 1) ∧
    (∀ g : loc F Q, (g : G) ∈ LocalInertiaGroup F Q → ψ g = 1) ∧
    ∀ g : loc F Q, (g : G) = φ → ψ g = Multiplicative.ofAdd 1) ∧
  (∀ r : ℕ, r.Prime → GaloisComparison.qq F Q ≡ 1 [MOD r] → ∃ ψ : loc F Q →* Multiplicative (ZMod r),
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : loc F Q, (g : G) ∈ Gal N → ψ g = 1) ∧
    (∃ g : loc F Q, (g : G) ∈ LocalInertiaGroup F Q ∧ ψ g = Multiplicative.ofAdd 1) ∧
    ∀ g : loc F Q, (g : G) = φ → ψ g = 1)

lemma exists_localCharacters {F : Fld} (fF : FiniteDimensional ℚ F) {Q : Ideal Zb} (mQ : Q.IsMaximal) : ∃ φ, HasLocalCharacters F Q φ :=
  locCh ClassFieldsTheory.classFieldTheory_of_reciprocity (ptP F fF Q mQ)

lemma ss1 (x y : Multiplicative (ZMod 1)) : x = y := Subsingleton.elim (α := ZMod 1) x y

lemma spec₁ {F : Fld} {D : Set (Ideal Zb)} {φ : Ideal Zb → G} {Q₁ : Ideal Zb} {e : ℕ} (he : e = 1 ∨ e.Prime)
    (hn : 0 < e) (hL : ∀ Q, (Q ∈ D ∨ Q = Q₁) → HasLocalCharacters F Q (φ Q)) (hq : ∀ Q ∈ D, GaloisComparison.qq F Q ≡ 1 [MOD e]) (Q : Ideal Zb) :
    ∃ (ψ : loc F Q →* Multiplicative (ZMod e)) (M : Fld), FiniteDimensional ℚ M ∧
      (∀ g : loc F Q, (g : G) ∈ Gal M → ψ g = 1) ∧
      (Q ∈ D → (∀ g : loc F Q, (g : G) = φ Q → ψ g = 1) ∧
        ∃ g : loc F Q, (g : G) ∈ LocalInertiaGroup F Q ∧ ψ g = Multiplicative.ofAdd 1) ∧
      (Q ∉ D → Q = Q₁ → ∀ g : loc F Q, (g : G) = φ Q → ψ g = Multiplicative.ofAdd 1) ∧
      (Q ∉ D → Q ≠ Q₁ → ∀ g, ψ g = 1) := by
  by_cases m : Q ∈ D
  · rcases he with rfl | hp
    · exact ⟨1, ⊥, inferInstance, fun _ _ => rfl, fun _ => ⟨fun _ _ => rfl, 1, one_mem _, ss1 _ _⟩,
        fun z => absurd m z, fun z => absurd m z⟩
    · obtain ⟨ψ, ⟨N, fN, k⟩, h2, h3⟩ := (hL Q (.inl m)).2.2 e hp (hq Q m)
      exact ⟨ψ, N, fN, k, fun _ => ⟨h3, h2⟩, fun z => absurd m z, fun z => absurd m z⟩
  by_cases q : Q = Q₁
  · obtain ⟨ψ, ⟨N, fN, k⟩, -, h3⟩ := (hL Q (.inr q)).2.1 e hn
    exact ⟨ψ, N, fN, k, fun z => absurd z m, fun _ _ => h3, fun _ z => absurd q z⟩
  · exact ⟨1, ⊥, inferInstance, fun _ _ => rfl, fun z => absurd z m, fun _ z => absurd z q, fun _ _ _ => rfl⟩

lemma spec₂ {F : Fld} {D : Set (Ideal Zb)} {φ : Ideal Zb → G} {Q₁ : Ideal Zb} {e : ℕ} (hn : 0 < e)
    (hL : ∀ Q, (Q ∈ D ∨ Q = Q₁) → HasLocalCharacters F Q (φ Q)) (Q : Ideal Zb) :
    ∃ (ψ : loc F Q →* Multiplicative (ZMod e)) (M : Fld), FiniteDimensional ℚ M ∧
      (∀ g : loc F Q, (g : G) ∈ Gal M → ψ g = 1) ∧
      ((Q ∈ D ∨ Q = Q₁) → (∀ g : loc F Q, (g : G) ∈ LocalInertiaGroup F Q → ψ g = 1) ∧
        ∀ g : loc F Q, (g : G) = φ Q → ψ g = Multiplicative.ofAdd 1) ∧
      (Q ∉ D → Q ≠ Q₁ → ∀ g, ψ g = 1) := by
  by_cases m : Q ∈ D ∨ Q = Q₁
  · obtain ⟨ψ, ⟨N, fN, k⟩, h2, h3⟩ := (hL Q m).2.1 e hn
    exact ⟨ψ, N, fN, k, fun _ => ⟨h2, h3⟩, fun a b => (m.elim a b).elim⟩
  · push Not at m
    exact ⟨1, ⊥, inferInstance, fun _ _ => rfl, fun z => absurd z (by tauto), fun _ _ _ => rfl⟩

def IsQuadraticNotContained (F Y E : Fld) : Prop := ∃ r ∈ Gal F ⊓ Gal Y, r ∉ Gal E ∧
  ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E

lemma cmAny {F Y E : Fld} {δ : Prop} {n : ℕ} (tF : TR F) (trE : TR E) (gE : GalOver F E)
    (hδ : δ → IsQuadraticNotContained F Y E ∧ n.Prime) (hn : n = 1 ∨ n.Prime) {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps F T)
    (sp : ∀ Q ∈ T, loc F Q ≤ Gal E) (ψ : ∀ Q : Ideal Zb, loc F Q →* Multiplicative (ZMod n)) (Mψ : Ideal Zb → Fld)
    (fM : ∀ Q, FiniteDimensional ℚ (Mψ Q)) (h : ∀ Q ∈ T, ∀ g : loc F Q, (g : G) ∈ Gal (Mψ Q) → ψ Q g = 1) :
    ∃ χ : G → Multiplicative (ZMod n), CharacterWithConjugationSign F E δ χ ∧ ∀ Q ∈ T, ∀ g : loc F Q, χ g = ψ Q g := by
  by_cases d : δ
  · obtain ⟨⟨r, hr, rn, two⟩, hp⟩ := hδ d
    have e : δ = True := propext (iff_true_intro d)
    rw [e]
    exact exists_anticyclotomic_character trE gE hr.1 rn two hp T hT sp ψ Mψ fM h
  · have e : δ = False := propext (iff_false_intro d)
    rw [e]
    exact cmCyc tF gE.1 hn T hT ψ Mψ fM h

lemma exists_prescribed_values_three {E Y : Fld} {e b d : ℕ} [NeZero e] [NeZero b] [NeZero d] {χ₁ : G → Multiplicative (ZMod e)}
    {χ₂ : G → Multiplicative (ZMod b)} {χ₃ : G → Multiplicative (ZMod d)} (h₁ : IsHom (Gal E) χ₁)
    (h₂ : IsHom (Gal E) χ₂) (h₃ : IsHom (Gal E) χ₃)
    (s₁ : ∃ s ∈ Gal E ⊓ Gal Y, χ₁ s = Multiplicative.ofAdd 1 ∧ χ₂ s = 1 ∧ χ₃ s = 1)
    (s₂ : ∃ s ∈ Gal E ⊓ Gal Y, χ₁ s = 1 ∧ χ₂ s = Multiplicative.ofAdd 1 ∧ χ₃ s = 1)
    (s₃ : ∃ s ∈ Gal E ⊓ Gal Y, χ₁ s = 1 ∧ χ₂ s = 1 ∧ χ₃ s = Multiplicative.ofAdd 1) (x y z) :
    ∃ t ∈ Gal E ⊓ Gal Y, χ₁ t = x ∧ χ₂ t = y ∧ χ₃ t = z := by
  obtain ⟨t₁, ht₁, a₁, a₂, a₃⟩ := s₁
  obtain ⟨t₂, ht₂, b₁, b₂, b₃⟩ := s₂
  obtain ⟨t₃, ht₃, d₁, d₂, d₃⟩ := s₃
  obtain ⟨i, rfl⟩ := gen_pow x
  obtain ⟨j, rfl⟩ := gen_pow y
  obtain ⟨k, rfl⟩ := gen_pow z
  refine ⟨t₁ ^ i * t₂ ^ j * t₃ ^ k, mul_mem (mul_mem (pow_mem ht₁ i) (pow_mem ht₂ j)) (pow_mem ht₃ k), ?_⟩
  have e₁ : t₁ ∈ Gal E := ht₁.1
  have e₂ : t₂ ∈ Gal E := ht₂.1
  have e₃ : t₃ ∈ Gal E := ht₃.1
  have ev : ∀ {A : Type} [CommGroup A] {χ : G → A}, IsHom (Gal E) χ →
      χ (t₁ ^ i * t₂ ^ j * t₃ ^ k) = χ t₁ ^ i * χ t₂ ^ j * χ t₃ ^ k := fun h => by
    rw [h _ (mul_mem (pow_mem e₁ i) (pow_mem e₂ j)) _ (pow_mem e₃ k), h _ (pow_mem e₁ i) _ (pow_mem e₂ j),
      ke.hom_pow h e₁, ke.hom_pow h e₂, ke.hom_pow h e₃]
  rw [ev h₁, ev h₂, ev h₃, a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃]
  simp

lemma multiplicative_zmod_pow_card_eq_one {n : ℕ} [NeZero n] (x : Multiplicative (ZMod n)) : x ^ n = 1 := by
  have := pow_card_eq_one' (x := x)
  rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at this

lemma exists_value_sq_trivial {F E : Fld} {δ : Prop} {n : ℕ} [NeZero n] (on : Odd n) {χ : G → Multiplicative (ZMod n)}
    (c : CharacterWithConjugationSign F E δ χ) (gE : GalOver F E) {r : G} (hr : r ∈ Gal F) (rn : r ∉ Gal E) (r2 : r * r ∈ Gal E) :
    ∃ a, ∀ t ∈ Gal E, χ t = a → χ ((r * t) * (r * t)) = 1 := by
  have split : ∀ t ∈ Gal E, χ ((r * t) * (r * t)) = χ (r * t * r⁻¹) * χ (r * r) * χ t := fun t ht => by
    have := c.hom _ (mul_mem (gE.2 r hr t ht) r2) _ ht
    rw [c.hom _ (gE.2 r hr t ht) _ r2] at this
    rw [← this]
    congr 1; group
  by_cases d : δ
  · have x1 : χ (r * r) = 1 := by
      have := c.cj r hr _ r2
      rw [if_pos ⟨d, rn⟩, show r * (r * r) * r⁻¹ = r * r by group] at this
      have e2 : χ (r * r) ^ 2 = 1 := by
        rw [pow_two]; nth_rw 1 [this]; simp
      exact one_of_pow (Nat.coprime_two_left.2 on) e2 (multiplicative_zmod_pow_card_eq_one _)
    refine ⟨1, fun t ht e => ?_⟩
    rw [split t ht, c.cj1 hr ht e, x1, e]; simp
  · obtain ⟨q, hq⟩ := on
    refine ⟨(χ (r * r) ^ (q + 1))⁻¹, fun t ht e => ?_⟩
    rw [split t ht, c.cj r hr t ht, if_neg (fun z => d z.1), e]
    have : χ (r * r) ^ (2 * (q + 1)) = χ (r * r) := by
      rw [show 2 * (q + 1) = n + 1 by omega, pow_succ, multiplicative_zmod_pow_card_eq_one, one_mul]
    rw [pow_mul'] at this
    have key : ∀ y x : Multiplicative (ZMod n), y ^ 2 = x → y⁻¹ * x * y⁻¹ = 1 := fun y x h => by
      rw [← h, pow_two]; group
    exact key _ _ this

lemma chineseRemainder_second_factor {b d : ℕ} [NeZero b] [NeZero d] (cop : b.Coprime d) (a : Multiplicative (ZMod b) × Multiplicative (ZMod d)) :
    ∃ j : ℕ, ((Multiplicative.ofAdd (1 : ZMod b), Multiplicative.ofAdd (1 : ZMod d)) :
      Multiplicative (ZMod b) × Multiplicative (ZMod d)) ^ j = a := by
  obtain ⟨x, y⟩ := a
  obtain ⟨i, rfl⟩ := gen_pow x
  obtain ⟨k, rfl⟩ := gen_pow y
  refine ⟨Nat.chineseRemainder cop i k, ?_⟩
  have h := (Nat.chineseRemainder cop i k).2
  have e1 : (Multiplicative.ofAdd (1 : ZMod b)) ^ (Nat.chineseRemainder cop i k : ℕ) =
      Multiplicative.ofAdd (1 : ZMod b) ^ i := by
    rw [← ofAdd_nsmul, ← ofAdd_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h.1]
  have e2 : (Multiplicative.ofAdd (1 : ZMod d)) ^ (Nat.chineseRemainder cop i k : ℕ) =
      Multiplicative.ofAdd (1 : ZMod d) ^ k := by
    rw [← ofAdd_nsmul, ← ofAdd_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h.2]
  exact Prod.ext e1 e2

def sg {n : ℕ} (E : Fld) (δ : Prop) (h : G) : Multiplicative (ZMod n) →* Multiplicative (ZMod n) :=
  if δ ∧ h ∉ Gal E then invMonoidHom else MonoidHom.id _

lemma signAction_involutive {n : ℕ} (E : Fld) (δ : Prop) (h : G) (a : Multiplicative (ZMod n)) : sg E δ h (sg E δ h a) = a := by
  by_cases c : δ ∧ h ∉ Gal E <;> simp [sg, c]

lemma CharacterWithConjugationSign.sg {F E : Fld} {δ : Prop} {n : ℕ} {χ : G → Multiplicative (ZMod n)} (c : CharacterWithConjugationSign F E δ χ) {h g : G}
    (hh : h ∈ Gal F) (hg : g ∈ Gal E) : χ (h * g * h⁻¹) = PolarisedDeformation.hg.sg E δ h (χ g) := by
  rw [c.cj h hh g hg]
  by_cases q : δ ∧ h ∉ Gal E <;> simp [PolarisedDeformation.hg.sg, q]
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
open PolarisedDeformation.mh1 PolarisedDeformation.hf WeilDeligneTheory

lemma card_m {n : ℕ} [NeZero n] : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

lemma localShape_of_representatives {l : ℕ} {F E N M₀ Y : Fld} {D Z : Set (Ideal Zb)} {e b d : ℕ} [NeZero e] [NeZero b] [NeZero d]
    {δ₁ δ₃ : Prop} {χ₁ : G → Multiplicative (ZMod e)} {χ₂ : G → Multiplicative (ZMod b)}
    {χ₃ : G → Multiplicative (ZMod d)} (fF : FiniteDimensional ℚ F) (cc₁ : CharacterWithConjugationSign F E δ₁ χ₁) (cc₂ : CharacterWithConjugationSign F E False χ₂)
    (cc₃ : CharacterWithConjugationSign F E δ₃ χ₃) (pre : Pre F Y E N M₀ (fun g => (χ₁ g, χ₂ g, χ₃ g)))
    (mD : ∀ P ∈ D, P.IsMaximal)
    (cD : ∀ P ∈ D, ∃ Q, Q ∈ D ∧ loc F Q ≤ Gal E ∧ ∃ g ∈ Gal F, P = g • Q ∧
      InertiaFrobeniusShape F Q (fun g => ((χ₁ g, χ₂ g, χ₃ g) : Multiplicative (ZMod e) × Multiplicative (ZMod b) × Multiplicative (ZMod d))))
    (sp : ∀ P : Ideal Zb, (P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → loc F P ≤ Gal N)
    (cE : ∀ P ∈ D, loc F P ≤ Gal E) : LocalRamificationData l F E N D Z (fun g => (χ₁ g, χ₂ g, χ₃ g)) (b * d) e := by
  have fN := pre.trN.1
  have FN := pre.FE.trans pre.EN
  have LPP : ∀ P ∈ D, InertiaFrobeniusShape F P (fun g => ((χ₁ g, χ₂ g, χ₃ g) :
      Multiplicative (ZMod e) × Multiplicative (ZMod b) × Multiplicative (ZMod d))) := fun P hP => by
    obtain ⟨Q, hQ, lQ, g, hg, rfl, l⟩ := cD P hP
    have := mD Q hQ
    refine l.conj (E := E) hg (sg E δ₁ g) ((sg E False g).prodMap (sg E δ₃ g)) (signAction_involutive E δ₁ g)
      (fun a => Prod.ext (signAction_involutive E False g _) (signAction_involutive E δ₃ g _)) lQ fun x hx => ?_
    exact Prod.ext (cc₁.sg hg hx) (Prod.ext (cc₂.sg hg hx) (cc₃.sg hg hx))
  have hom : ∀ P ∈ D, IsHom (loc F P) (fun g => ((χ₁ g, χ₂ g, χ₃ g) :
      Multiplicative (ZMod e) × Multiplicative (ZMod b) × Multiplicative (ZMod d))) :=
    fun P hP x hx y hy => pre.hom x (cE P hP hx) y (cE P hP hy)
  have ker : ∀ P ∈ D, ∀ g ∈ loc F P, ((χ₁ g, χ₂ g, χ₃ g) :
      Multiplicative (ZMod e) × Multiplicative (ZMod b) × Multiplicative (ZMod d)) = 1 ↔ g ∈ Gal N :=
    fun P hP g hg => pre.ker g (cE P hP hg)
  refine ⟨sp, cE, fun P hP a => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · have := mD P hP
    exact (LPP P hP).sur (hom P hP) a
  · have := mD P hP
    rw [(LPP P hP).qq (hom P hP) FN (ker P hP), Nat.card_prod, card_m, card_m]
  · have := mD P hP
    rw [(LPP P hP).rel (hom P hP) FN (ker P hP), card_m]

theorem build {l : ℕ} {K Y E : Fld} {D Z : Set (Ideal Zb)} (hK : Fd K) (KY : K ≤ Y) (fY : FiniteDimensional ℚ Y)
    (gY : GalOver (kp K) Y) (hD : IsSplitPlaceSetAwayFromEll l K D) (hZ : IsSplitPlaceSetAwayFromEll l K Z) (dz : Disjoint D Z) {e b d : ℕ}
    (he : e = 1 ∨ (e.Prime ∧ Odd e)) (hb : b = 1 ∨ (b.Prime ∧ Odd b)) (hd : d = 1 ∨ (d.Prime ∧ Odd d))
    (cop : b.Coprime d) (qe : ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD e]) (fE : FiniteDimensional ℚ E) (trE : TR E)
    (gE : GalOver (kp K) E) {T₀ : Finset (Ideal Zb)} (rT : GreenbergWilesCohomology.Reps (kp K) T₀) {B : Finset ℕ}
    (hB : ∀ P ∈ T₀, ¬ Off B P) (good : ∀ Q ∈ T₀, Q ∈ D ∨ Q ∈ Z ∨ (Q.IsMaximal ∧ (l : Zb) ∈ Q))
    (cov : ∀ P : Ideal Zb, (P ∈ D ∨ P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → ∃ Q ∈ T₀, ∃ g ∈ Gal (kp K), P = g • Q)
    (gd : ∀ Q ∈ T₀, loc (kp K) Q ≤ Gal E) {δ₁ δ₃ : Prop} (two : E = kp K ∨ IsQuadraticNotContained (kp K) Y E)
    (h₁ : δ₁ → IsQuadraticNotContained (kp K) Y E ∧ e.Prime) (h₃ : δ₃ → IsQuadraticNotContained (kp K) Y E ∧ d.Prime) :
    ∃ (N M₀ : Fld) (χ₁ : G → Multiplicative (ZMod e)) (χ₂ : G → Multiplicative (ZMod b))
      (χ₃ : G → Multiplicative (ZMod d)), CharacterWithConjugationSign (kp K) E δ₁ χ₁ ∧ CharacterWithConjugationSign (kp K) E False χ₂ ∧ CharacterWithConjugationSign (kp K) E δ₃ χ₃ ∧
      Pre (kp K) Y E N M₀ (fun g => (χ₁ g, χ₂ g, χ₃ g)) ∧
      LocalRamificationData l (kp K) E N D Z (fun g => (χ₁ g, χ₂ g, χ₃ g)) (b * d) e := by
  set F := kp K with hFdef
  have tF : TR F := hK.1.tr
  have fF := tF.1
  have NZ : ∀ {n : ℕ}, (n = 1 ∨ (n.Prime ∧ Odd n)) → NeZero n := fun h => ⟨by
    rcases h with rfl | h
    · exact one_ne_zero
    · exact h.1.ne_zero⟩
  have := NZ he
  have := NZ hb
  have := NZ hd
  have gW : GalOver F (Y ⊔ E) := ⟨gY.1.trans le_sup_left, fun g hg h hh => by
    rw [Gal_sup] at hh ⊢
    exact ⟨gY.2 g hg _ hh.1, gE.2 g hg _ hh.2⟩⟩
  have fW : FiniteDimensional ℚ (Y ⊔ E : Fld) := inferInstance
  obtain ⟨Q₁, m₁, ⟨p₁, pp₁, pB₁, pQ₁⟩, l₁⟩ := exAux fF fW gW B
  obtain ⟨r₁, i₁⟩ := reps_insert rT hB m₁ pp₁ pB₁ pQ₁
  obtain ⟨Q₂, m₂, ⟨p₂, pp₂, pB₂, pQ₂⟩, l₂⟩ := exAux fF fW gW (insert p₁ B)
  obtain ⟨r₂, i₂⟩ := reps_insert r₁ i₁ m₂ pp₂ pB₂ pQ₂
  obtain ⟨Q₃, m₃, ⟨p₃, pp₃, pB₃, pQ₃⟩, l₃⟩ := exAux fF fW gW (insert p₂ (insert p₁ B))
  obtain ⟨r₃, i₃⟩ := reps_insert r₂ i₂ m₃ pp₃ pB₃ pQ₃
  have pB₂' : p₂ ∉ B := fun z => pB₂ (Finset.mem_insert_of_mem z)
  have pB₃' : p₃ ∉ B := fun z => pB₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem z))
  have ng : ∀ (Q' : Ideal Zb) (p : ℕ), p.Prime → p ∉ B → (p : Zb) ∈ Q' →
      ¬ (Q' ∈ D ∨ Q' ∈ Z ∨ (Q'.IsMaximal ∧ (l : Zb) ∈ Q')) := fun Q' p pp pB pQ h => by
    obtain ⟨Q, hQ, g, hg, e⟩ := cov Q' h
    exact ne_of_off (rT.1 Q hQ) (hB Q hQ) pp pB pQ (same_symm ⟨g, hg, e⟩)
  have n₁ : Q₁ ∉ D := fun z => ng _ _ pp₁ pB₁ pQ₁ (.inl z)
  have n₂ : Q₂ ∉ D := fun z => ng _ _ pp₂ pB₂' pQ₂ (.inl z)
  have n₃ : Q₃ ∉ D := fun z => ng _ _ pp₃ pB₃' pQ₃ (.inl z)
  have d₁₂ : Q₂ ≠ Q₁ := fun e' => pB₂ (by
    rw [prime_eq m₂ pp₂ pp₁ pQ₂ (e' ▸ pQ₁)]; exact Finset.mem_insert_self _ _)
  have d₁₃ : Q₃ ≠ Q₁ := fun e' => pB₃ (by
    rw [prime_eq m₃ pp₃ pp₁ pQ₃ (e' ▸ pQ₁)]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have d₂₃ : Q₃ ≠ Q₂ := fun e' => pB₃ (by
    rw [prime_eq m₃ pp₃ pp₂ pQ₃ (e' ▸ pQ₂)]; exact Finset.mem_insert_self _ _)
  have hLC : ∀ Q : Ideal Zb, Q.IsMaximal → ∃ φ, HasLocalCharacters F Q φ := fun Q h => exists_localCharacters fF h
  choose! φ hφ using hLC
  have qF : ∀ Q ∈ D, GaloisComparison.qq F Q ≡ 1 [MOD e] := fun Q hQ => by
    have e₀ : loc F Q = loc K Q := le_antisymm (fun y hy => ⟨hy.1, hD.spl Q hQ hy⟩)
      fun y hy => ⟨hy.1, Gal_anti hK.1.le hy.2⟩
    rw [ke.residueCard_eq_of_decomposition_eq fF hK.1.fd (hD.max Q hQ) e₀]
    exact qe Q hQ
  have he' : e = 1 ∨ e.Prime := he.imp_right And.left
  have hb' : b = 1 ∨ b.Prime := hb.imp_right And.left
  have hd' : d = 1 ∨ d.Prime := hd.imp_right And.left
  choose ψ₁ M₁ f₁ k₁ a₁ b₁ c₁ using spec₁ (F := F) (D := D) (φ := φ) (Q₁ := Q₁) he'
    (Nat.pos_of_ne_zero (NeZero.ne e)) (fun Q h => hφ Q (h.elim (hD.max Q) (· ▸ m₁))) qF
  choose ψ₂ M₂ f₂ k₂ a₂ c₂ using spec₂ (F := F) (D := D) (φ := φ) (Q₁ := Q₂) (e := b)
    (Nat.pos_of_ne_zero (NeZero.ne b)) (fun Q h => hφ Q (h.elim (hD.max Q) (· ▸ m₂)))
  choose ψ₃ M₃ f₃ k₃ a₃ c₃ using spec₂ (F := F) (D := D) (φ := φ) (Q₁ := Q₃) (e := d)
    (Nat.pos_of_ne_zero (NeZero.ne d)) (fun Q h => hφ Q (h.elim (hD.max Q) (· ▸ m₃)))
  have lE : ∀ {Q : Ideal Zb}, loc F Q ≤ Gal (Y ⊔ E) → loc F Q ≤ Gal E := fun h => h.trans (Gal_anti le_sup_right)
  have sp : ∀ Q ∈ insert Q₃ (insert Q₂ (insert Q₁ T₀)), loc F Q ≤ Gal E := fun Q hQ => by
    rcases Finset.mem_insert.1 hQ with rfl | hQ
    · exact lE l₃
    rcases Finset.mem_insert.1 hQ with rfl | hQ
    · exact lE l₂
    rcases Finset.mem_insert.1 hQ with rfl | hQ
    · exact lE l₁
    exact gd Q hQ
  obtain ⟨χ₁, cc₁, lc₁⟩ := cmAny tF trE gE h₁ he' r₃ sp ψ₁ M₁ f₁ fun Q _ g hg => k₁ Q g hg
  obtain ⟨χ₂, cc₂, lc₂⟩ := cmAny (δ := False) (Y := Y) tF trE gE (fun h => h.elim) hb' r₃ sp ψ₂ M₂ f₂ fun Q _ g hg => k₂ Q g hg
  obtain ⟨χ₃, cc₃, lc₃⟩ := cmAny tF trE gE h₃ hd' r₃ sp ψ₃ M₃ f₃ fun Q _ g hg => k₃ Q g hg
  have T₁ : Q₁ ∈ insert Q₃ (insert Q₂ (insert Q₁ T₀)) := by simp
  have T₂ : Q₂ ∈ insert Q₃ (insert Q₂ (insert Q₁ T₀)) := by simp
  have T₃ : Q₃ ∈ insert Q₃ (insert Q₂ (insert Q₁ T₀)) := by simp
  have TT : ∀ {Q}, Q ∈ T₀ → Q ∈ insert Q₃ (insert Q₂ (insert Q₁ T₀)) := fun h => by simp [h]
  have sG : ∀ {Q : Ideal Zb}, Q.IsMaximal → loc F Q ≤ Gal (Y ⊔ E) → φ Q ∈ Gal E ⊓ Gal Y ∧ φ Q ∈ loc F Q := fun {Q} m l => by
    have fr := (hφ Q m).1
    have L := frob_loc fr
    have h := l L
    rw [Gal_sup] at h
    exact ⟨⟨h.2, h.1⟩, L⟩
  obtain ⟨A₁, L₁⟩ := sG m₁ l₁
  obtain ⟨A₂, L₂⟩ := sG m₂ l₂
  obtain ⟨A₃, L₃⟩ := sG m₃ l₃
  have s₁ : ∃ s ∈ Gal E ⊓ Gal Y, χ₁ s = Multiplicative.ofAdd 1 ∧ χ₂ s = 1 ∧ χ₃ s = 1 :=
    ⟨φ Q₁, A₁, (lc₁ Q₁ T₁ ⟨_, L₁⟩).trans (b₁ Q₁ n₁ rfl _ rfl), (lc₂ Q₁ T₁ ⟨_, L₁⟩).trans (c₂ Q₁ n₁ d₁₂.symm _),
      (lc₃ Q₁ T₁ ⟨_, L₁⟩).trans (c₃ Q₁ n₁ d₁₃.symm _)⟩
  have s₂ : ∃ s ∈ Gal E ⊓ Gal Y, χ₁ s = 1 ∧ χ₂ s = Multiplicative.ofAdd 1 ∧ χ₃ s = 1 :=
    ⟨φ Q₂, A₂, (lc₁ Q₂ T₂ ⟨_, L₂⟩).trans (c₁ Q₂ n₂ d₁₂ _), (lc₂ Q₂ T₂ ⟨_, L₂⟩).trans ((a₂ Q₂ (.inr rfl)).2 _ rfl),
      (lc₃ Q₂ T₂ ⟨_, L₂⟩).trans (c₃ Q₂ n₂ d₂₃.symm _)⟩
  have s₃ : ∃ s ∈ Gal E ⊓ Gal Y, χ₁ s = 1 ∧ χ₂ s = 1 ∧ χ₃ s = Multiplicative.ofAdd 1 :=
    ⟨φ Q₃, A₃, (lc₁ Q₃ T₃ ⟨_, L₃⟩).trans (c₁ Q₃ n₃ d₁₃ _), (lc₂ Q₃ T₃ ⟨_, L₃⟩).trans (c₂ Q₃ n₃ d₂₃ _),
      (lc₃ Q₃ T₃ ⟨_, L₃⟩).trans ((a₃ Q₃ (.inr rfl)).2 _ rfl)⟩
  have od : ∀ {n : ℕ}, (n = 1 ∨ (n.Prime ∧ Odd n)) → Odd n := fun h => by
    rcases h with rfl | h
    · exact odd_one
    · exact h.2
  have two' : E = F ∨ ∃ r ∈ Gal F ⊓ Gal Y, r ∉ Gal E ∧ r * r ∈ Gal E ∧ χ₁ (r * r) = 1 ∧ χ₂ (r * r) = 1 ∧
      χ₃ (r * r) = 1 ∧ ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E := by
    rcases two with h | ⟨r₀, hr₀, rn, tw⟩
    · exact .inl h
    have rF : r₀ ∈ Gal F := hr₀.1
    have rY : r₀ ∈ Gal Y := hr₀.2
    have r2E := tw r₀ rF r₀ rF rn rn
    obtain ⟨x₁, hx₁⟩ := exists_value_sq_trivial (od he) cc₁ gE rF rn r2E
    obtain ⟨x₂, hx₂⟩ := exists_value_sq_trivial (od hb) cc₂ gE rF rn r2E
    obtain ⟨x₃, hx₃⟩ := exists_value_sq_trivial (od hd) cc₃ gE rF rn r2E
    obtain ⟨t, ht, e₁, e₂, e₃⟩ := exists_prescribed_values_three cc₁.hom cc₂.hom cc₃.hom s₁ s₂ s₃ x₁ x₂ x₃
    have tE : t ∈ Gal E := ht.1
    have tY : t ∈ Gal Y := ht.2
    have tF' : t ∈ Gal F := Gal_anti gE.1 tE
    have nz : r₀ * t ∉ Gal E := fun z => rn (by simpa using mul_mem z (inv_mem tE))
    have mF : r₀ * t ∈ Gal F := mul_mem rF tF'
    exact .inr ⟨r₀ * t, Subgroup.mem_inf.2 ⟨mF, mul_mem rY tY⟩, nz, tw _ mF _ mF nz nz, hx₁ t tE e₁, hx₂ t tE e₂,
      hx₃ t tE e₃, tw⟩
  obtain ⟨N, M₀, pre⟩ := pre_of fE trE gE he hb hd cc₁ cc₂ cc₃ s₁ s₂ s₃ two'
  have cE : ∀ P : Ideal Zb, (P ∈ D ∨ P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → loc F P ≤ Gal E := fun P h => by
    obtain ⟨Q, hQ, g, hg, rfl⟩ := cov P h
    exact decomposition_smul_le_gal_of_galOver gE hg (gd Q hQ)
  have sp' : ∀ P : Ideal Zb, (P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → loc F P ≤ Gal N := fun P h y hy => by
    have gP : P ∈ D ∨ P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P) := .inr h
    have yE := cE P gP hy
    obtain ⟨Q, hQ, g, hg, rfl⟩ := cov P gP
    have nQ : Q ∉ D := fun z => by
      have z' := hD.inv Q z g hg
      rcases h with h | h
      · exact Set.disjoint_left.1 dz z' h
      · exact hD.ne _ z' h.2
    have q₁ : Q ≠ Q₁ := fun e' => ng _ _ pp₁ pB₁ pQ₁ (e' ▸ good Q hQ)
    have q₂ : Q ≠ Q₂ := fun e' => ng _ _ pp₂ pB₂' pQ₂ (e' ▸ good Q hQ)
    have q₃ : Q ≠ Q₃ := fun e' => ng _ _ pp₃ pB₃' pQ₃ (e' ▸ good Q hQ)
    have y2 : y ∈ Gal F := hy.2
    have y3 : g⁻¹ * y * g ∈ Gal F := mul_mem (mul_mem (inv_mem hg) y2) hg
    have hy₀ : g⁻¹ * y * g ∈ loc F Q := ⟨mem_Dec_smul.1 hy.1, y3⟩
    have E₀ := gd Q hQ hy₀
    have ee : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
    have e₁ := cc₁.cj1 hg E₀ ((lc₁ Q (TT hQ) ⟨_, hy₀⟩).trans (c₁ Q nQ q₁ _))
    have e₂ := cc₂.cj1 hg E₀ ((lc₂ Q (TT hQ) ⟨_, hy₀⟩).trans (c₂ Q nQ q₂ _))
    have e₃ := cc₃.cj1 hg E₀ ((lc₃ Q (TT hQ) ⟨_, hy₀⟩).trans (c₃ Q nQ q₃ _))
    rw [ee] at e₁ e₂ e₃
    exact (pre.ker y yE).1 (Prod.ext e₁ (Prod.ext e₂ e₃))
  have cD : ∀ P ∈ D, ∃ Q, Q ∈ D ∧ loc F Q ≤ Gal E ∧ ∃ g ∈ Gal F, P = g • Q ∧
      InertiaFrobeniusShape F Q (fun g => ((χ₁ g, χ₂ g, χ₃ g) :
        Multiplicative (ZMod e) × Multiplicative (ZMod b) × Multiplicative (ZMod d))) := fun P hP => by
    obtain ⟨Q, hQ, g, hg, rfl⟩ := cov P (.inl hP)
    have qD : Q ∈ D := by simpa using hD.inv _ hP g⁻¹ (inv_mem hg)
    refine ⟨Q, qD, gd Q hQ, g, hg, rfl, ?_⟩
    have mQ := hD.max Q qD
    obtain ⟨e1, i, iI, ei⟩ := a₁ Q qD
    obtain ⟨u₂, v₂⟩ := a₂ Q (.inl qD)
    obtain ⟨u₃, v₃⟩ := a₃ Q (.inl qD)
    have fr := (hφ Q mQ).1
    have L := frob_loc fr
    have w₂ : χ₂ (φ Q) = Multiplicative.ofAdd 1 := (lc₂ Q (TT hQ) ⟨_, L⟩).trans (v₂ _ rfl)
    have w₃ : χ₃ (φ Q) = Multiplicative.ofAdd 1 := (lc₃ Q (TT hQ) ⟨_, L⟩).trans (v₃ _ rfl)
    have w₁ : χ₁ (i : G) = Multiplicative.ofAdd 1 := (lc₁ Q (TT hQ) i).trans ei
    refine ⟨⟨φ Q, i, fr, iI, (lc₁ Q (TT hQ) ⟨_, L⟩).trans (e1 _ rfl),
      Prod.ext ((lc₂ Q (TT hQ) i).trans (u₂ i iI)) ((lc₃ Q (TT hQ) i).trans (u₃ i iI)), fun a => ?_, fun a => ?_⟩,
      fun g' hg' => ?_⟩
    · change ∃ j : ℕ, (χ₂ (φ Q), χ₃ (φ Q)) ^ j = a
      rw [w₂, w₃]; exact chineseRemainder_second_factor cop a
    · change ∃ j : ℕ, (χ₁ (i : G)) ^ j = a
      rw [w₁]; exact gen_pow a
    · have gL : g' ∈ loc F Q := ⟨Ine_le_Dec Q hg'.1, hg'.2⟩
      exact Prod.ext ((lc₂ Q (TT hQ) ⟨_, gL⟩).trans (u₂ _ hg')) ((lc₃ Q (TT hQ) ⟨_, gL⟩).trans (u₃ _ hg'))
  exact ⟨N, M₀, χ₁, χ₂, χ₃, cc₁, cc₂, cc₃, pre, localShape_of_representatives fF cc₁ cc₂ cc₃ pre hD.max cD sp' fun P hP => cE P (.inl hP)⟩
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
open PolarisedDeformation.mh1 PolarisedDeformation.hf WeilDeligneTheory
open Multiplicative (ofAdd toAdd)

lemma eqA {n : ℕ} {x y a : ZMod n} (h : (ofAdd x)⁻¹ * ofAdd a * ofAdd y = 1) : x = 1 * y + a := by
  have := congrArg toAdd h
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one] at this
  linear_combination -this

lemma eqB {n : ℕ} {x y a : ZMod n} (h : (ofAdd x)⁻¹ * ofAdd a * (ofAdd y)⁻¹ = 1) : x = -1 * y + a := by
  have := congrArg toAdd h
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one] at this
  linear_combination -this

lemma eqC {n : ℕ} {x y a : ZMod n} (h : (ofAdd x)⁻¹ * ofAdd a * ofAdd y = 1) : x = y + a := by
  simpa using eqA h

lemma isHom_inv_mul_mul {A : Type} [CommGroup A] {H : Subgroup G} {χ : G → A} (h : IsHom H χ) {a g b : G} (ha : a ∈ H)
    (hg : g ∈ H) (hb : b ∈ H) : χ (a⁻¹ * g * b) = (χ a)⁻¹ * χ g * χ b := by
  rw [h _ (mul_mem (inv_mem ha) hg) _ hb, h _ (inv_mem ha) _ hg, th_inv h ha]

theorem aff {K L F Y E N M₀ : Fld} {A : Type} [CommGroup A] {Θ : G → A} (C : Cx K L F Y E N M₀ Θ)
    (gE : GalOver F E) {l c c' : ℕ} (two : ∃ r ∈ Gal M₀ ⊓ Gal Y, r ∉ Gal E ∧
      ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E) (hc : cyc l ≤ Y)
    {ξ₁ : G → Multiplicative (ZMod l)} {ξ₂ : G → Multiplicative (ZMod c')} (c₁ : CharacterWithConjugationSign F E True ξ₁)
    (c₂ : CharacterWithConjugationSign F E False ξ₂) (kN : ∀ g ∈ Gal N, ξ₁ g = 1 ∧ ξ₂ g = 1)
    (σ : Fin c → G) (hσ : ∀ j, σ j ∈ Gal E ∧ σ j ∈ Gal L)
    (e : Fin c ≃ ZMod l × ZMod c') (hv : ∀ j, ξ₁ (σ j) = ofAdd (e j).1 ∧ ξ₂ (σ j) = ofAdd (e j).2)
    (cap : Gal (N ⊔ L) = Gal (M₀ ⊔ L) ⊓ Gal (E ⊔ L))
    (sur : ∀ b d, ∃ g ∈ Gal E ⊓ Gal Y, ξ₁ g = ofAdd b ∧ ξ₂ g = ofAdd d) :
    (∀ g ∈ Gal L, ∃ (s b : ZMod l) (d : ZMod c'), (s = 1 ∨ s = -1) ∧ ActsAffinelyOnCosets (M₀ ⊔ L) σ e g s b d) ∧
      ∀ (b : ZMod l) (d : ZMod c'), ∃ g ∈ Gal L ⊓ Gal (cyc l), ActsAffinelyOnCosets (M₀ ⊔ L) σ e g (-1) b d := by
  obtain ⟨r, hr, rn, tw⟩ := two
  obtain ⟨ρ, ρL, ρY, ρN⟩ := C.lift hr.2
  have r1 : r ∈ Gal M₀ := hr.1
  have gM : Gal N ≤ Gal M₀ := Gal_anti C.pre.MN
  have gNE : Gal N ≤ Gal E := Gal_anti C.pre.EN
  have ρM : ρ ∈ Gal M₀ := by simpa using mul_mem r1 (inv_mem (gM ρN))
  have ρn : ρ ∉ Gal E := fun z => rn (by simpa using mul_mem z (gNE ρN))
  have ρi : ρ⁻¹ ∉ Gal E := fun z => ρn (by simpa using inv_mem z)
  have gF : Gal L ≤ Gal F := Gal_anti C.FLeL₂
  have ρF := gF ρL
  have inN : ∀ y, y ∈ Gal (M₀ ⊔ L) → y ∈ Gal E → y ∈ Gal L → y ∈ Gal N := fun y h1 h2 h3 => by
    have : y ∈ Gal (E ⊔ L) := by rw [Gal_sup]; exact Subgroup.mem_inf.2 ⟨h2, h3⟩
    have m : y ∈ Gal (N ⊔ L) := cap ▸ Subgroup.mem_inf.2 ⟨h1, this⟩
    exact Gal_anti le_sup_left m
  have ρMt : ρ ∈ Gal (M₀ ⊔ L) := by rw [Gal_sup]; exact Subgroup.mem_inf.2 ⟨ρM, ρL⟩
  have gML : Gal (M₀ ⊔ L) ≤ Gal L := Gal_anti le_sup_right
  have core : ∀ g ∈ Gal L, g ∉ Gal E → ActsAffinelyOnCosets (M₀ ⊔ L) σ e g (-1) (toAdd (ξ₁ (g * ρ⁻¹))) (toAdd (ξ₂ (g * ρ⁻¹))) := fun g hg gn i j hij => by
    have h₀ : g * ρ⁻¹ ∈ Gal E := tw g (gF hg) ρ⁻¹ (inv_mem ρF) gn ρi
    have sj : ρ * σ j * ρ⁻¹ ∈ Gal E := gE.2 ρ ρF _ (hσ j).1
    have y1 : (σ i)⁻¹ * (g * ρ⁻¹) * (ρ * σ j * ρ⁻¹) = (σ i)⁻¹ * g * σ j * ρ⁻¹ := by group
    have y2 : (σ i)⁻¹ * (g * ρ⁻¹) * (ρ * σ j * ρ⁻¹) ∈ Gal N := by
      refine inN _ (y1 ▸ mul_mem hij (inv_mem ρMt)) (mul_mem (mul_mem (inv_mem (hσ i).1) h₀) sj) ?_
      exact y1 ▸ gML (mul_mem hij (inv_mem ρMt))
    obtain ⟨k₁, k₂⟩ := kN _ y2
    rw [isHom_inv_mul_mul c₁.hom (hσ i).1 h₀ sj, c₁.cj ρ ρF _ (hσ j).1, if_pos ⟨trivial, ρn⟩, (hv i).1, (hv j).1] at k₁
    rw [isHom_inv_mul_mul c₂.hom (hσ i).1 h₀ sj, c₂.cj ρ ρF _ (hσ j).1, if_neg (fun z => z.1), (hv i).2, (hv j).2] at k₂
    exact Prod.ext (eqB k₁) (eqC k₂)
  refine ⟨fun g hg => ?_, fun b d => ?_⟩
  · by_cases m : g ∈ Gal E
    · refine ⟨1, toAdd (ξ₁ g), toAdd (ξ₂ g), .inl rfl, fun i j hij => ?_⟩
      have y2 : (σ i)⁻¹ * g * σ j ∈ Gal N := inN _ hij (mul_mem (mul_mem (inv_mem (hσ i).1) m) (hσ j).1) (gML hij)
      obtain ⟨k₁, k₂⟩ := kN _ y2
      rw [isHom_inv_mul_mul c₁.hom (hσ i).1 m (hσ j).1, (hv i).1, (hv j).1] at k₁
      rw [isHom_inv_mul_mul c₂.hom (hσ i).1 m (hσ j).1, (hv i).2, (hv j).2] at k₂
      exact Prod.ext (eqA k₁) (eqC k₂)
    · exact ⟨-1, _, _, .inr rfl, core g hg m⟩
  · obtain ⟨t, ht, e₁, e₂⟩ := sur b d
    obtain ⟨t', tL, tY, tN⟩ := C.lift ht.2
    have t1 : t ∈ Gal E := ht.1
    have tE : t' ∈ Gal E := by simpa using mul_mem t1 (inv_mem (gNE tN))
    have v₁ : ξ₁ t' = ofAdd b := by
      have := c₁.hom t' tE _ (gNE tN)
      rw [mul_inv_cancel_left, (kN _ tN).1, mul_one] at this
      exact this.symm.trans e₁
    have v₂ : ξ₂ t' = ofAdd d := by
      have := c₂.hom t' tE _ (gNE tN)
      rw [mul_inv_cancel_left, (kN _ tN).2, mul_one] at this
      exact this.symm.trans e₂
    have gn : t' * ρ ∉ Gal E := fun z => ρn (by simpa using mul_mem (inv_mem tE) z)
    have gL : t' * ρ ∈ Gal L := mul_mem tL ρL
    have gY : t' * ρ ∈ Gal Y := mul_mem tY ρY
    refine ⟨t' * ρ, Subgroup.mem_inf.2 ⟨gL, Gal_anti hc gY⟩, ?_⟩
    have := core _ gL gn
    rwa [mul_inv_cancel_right, v₁, v₂, toAdd_ofAdd, toAdd_ofAdd] at this
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hf
open PolarisedDeformation.mh1 PolarisedDeformation.hg WeilDeligneTheory
open Multiplicative (ofAdd toAdd)

lemma exists_mem_gal_inf_cyclotomic_affine_neg_one {K L F Y E N M₀ : Fld} {A : Type} [CommGroup A] {Θ : G → A} (C : Cx K L F Y E N M₀ Θ)
    (gE : GalOver F E) {l c c' : ℕ} (hE : E ≠ F) (hc : cyc l ≤ Y)
    {ξ₁ : G → Multiplicative (ZMod l)} {ξ₂ : G → Multiplicative (ZMod c')} (c₁ : CharacterWithConjugationSign F E True ξ₁)
    (c₂ : CharacterWithConjugationSign F E False ξ₂) (q : A ≃ ZMod l × ZMod c')
    (qv : ∀ g, ξ₁ g = ofAdd (q (Θ g)).1 ∧ ξ₂ g = ofAdd (q (Θ g)).2) (q1 : q 1 = 0) (σ : Fin c → G) (ε : Fin c ≃ A)
    (hσ : ∀ j, σ j ∈ Gal E ∧ σ j ∈ Gal L ∧ σ j ∈ Gal Y ∧ Θ (σ j) = ε j)
    (cap : Gal (N ⊔ L) = Gal (M₀ ⊔ L) ⊓ Gal (E ⊔ L)) :
    (∀ g ∈ Gal L, ∃ (s b : ZMod l) (d : ZMod c'), (s = 1 ∨ s = -1) ∧ ActsAffinelyOnCosets (M₀ ⊔ L) σ (ε.trans q) g s b d) ∧
      ∀ (b : ZMod l) (d : ZMod c'), ∃ g ∈ Gal L ⊓ Gal (cyc l), ActsAffinelyOnCosets (M₀ ⊔ L) σ (ε.trans q) g (-1) b d := by
  have two : ∃ r ∈ Gal M₀ ⊓ Gal Y, r ∉ Gal E ∧
      ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E := by
    rcases C.pre.two with ⟨e, -⟩ | h
    · exact absurd e hE
    · exact h
  refine aff C gE two hc c₁ c₂ (fun g hg => ?_) σ (fun j => ⟨(hσ j).1, (hσ j).2.1⟩) _ (fun j => ?_) cap fun b d => ?_
  · have e := (C.pre.ker g (Gal_anti C.pre.EN hg)).2 hg
    have v := qv g
    rw [e, q1] at v
    exact ⟨v.1, v.2⟩
  · have v := qv (σ j)
    rw [(hσ j).2.2.2] at v
    exact v
  · obtain ⟨g, hg, e⟩ := C.pre.sur (q.symm (b, d))
    have v := qv g
    rw [e, q.apply_symm_apply] at v
    exact ⟨g, hg, v.1, v.2⟩

theorem auxiliaryFieldsExist_of_fields (hFl : PolarisedDeformation.K.Fl) : AuxiliaryFieldsExist := by
  intro l m k a _ K X D Z hm m2 hk ok km ha hla hK fX gX hD hq hkD nD hZ dz
  have hl : l.Prime := Fact.out
  have fK := hK.1.fd
  have tF : TR (kp K) := hK.1.tr
  have fF := tF.1
  have FK := hK.1.le
  have fc := fd_cyc (n := l) hl.pos
  have XY : X ≤ X ⊔ K ⊔ cyc l := le_sup_left.trans le_sup_left
  have KY : K ≤ X ⊔ K ⊔ cyc l := le_sup_right.trans le_sup_left
  have cY : cyc l ≤ X ⊔ K ⊔ cyc l := le_sup_right
  have fY : FiniteDimensional ℚ (X ⊔ K ⊔ cyc l : Fld) := inferInstance
  have gY : GalOver (kp K) (X ⊔ K ⊔ cyc l) := ⟨FK.trans KY, fun g hg h hh => by
    rw [Gal_sup, Gal_sup] at hh ⊢
    refine ⟨⟨gX.2 g hg _ hh.1.1, conj_mem_gal_of_cm_kp hK.1 hg hh.1.2⟩, mem_Gal_cyc.2 fun z hz => ?_⟩
    have := mem_Gal_cyc.1 hh.2 (g⁻¹ z) (by rw [← map_pow, hz, map_one])
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl⟩
  obtain ⟨BD, hBD⟩ := hD.fin
  obtain ⟨BZ, hBZ⟩ := hZ.fin
  have gA : ∀ P : Ideal Zb, (P ∈ D ∨ P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → P.IsMaximal ∧ ¬ Off (BD ∪ BZ ∪ {l}) P := fun P h => by
    rcases h with h | h | h
    · exact ⟨hD.max P h, fun o => hBD P h fun p hp => o p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))⟩
    · exact ⟨hZ.max P h, fun o => hBZ P h fun p hp => o p (Finset.mem_union_left _ (Finset.mem_union_right _ hp))⟩
    · exact ⟨h.1, fun o => o l (Finset.mem_union_right _ (by simp)) hl h.2⟩
  obtain ⟨T₀, t1, t2, t3⟩ := reps fF _ _ gA
  have rT : GreenbergWilesCohomology.Reps (kp K) T₀ := ⟨fun P h => (gA P (t1 P h)).1, t2⟩
  have hB : ∀ P ∈ T₀, ¬ Off (BD ∪ BZ ∪ {l}) P := fun P h => (gA P (t1 P h)).2
  have cov : ∀ P : Ideal Zb, (P ∈ D ∨ P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → ∃ Q ∈ T₀, ∃ g ∈ Gal (kp K), P = g • Q := t3
  have om : Odd m := hm.odd_of_ne_two m2
  have oc : Odd (m ^ a * k) := om.pow.mul ok
  have hd : k = 1 ∨ (k.Prime ∧ Odd k) := hk.imp_right (⟨·, ok⟩)
  have nzk : NeZero k := ⟨by rintro rfl; simp at ok⟩
  have nzm : NeZero m := ⟨hm.ne_zero⟩
  by_cases hlc : l ∣ m ^ a * k
  · have a1 : a = 1 := hla hlc
    subst a1
    obtain ⟨E, fE, trE, gE, sE, r, hr, rn, tw⟩ := exE tF fY gY rT hB
    have QDd : IsQuadraticNotContained (kp K) (X ⊔ K ⊔ cyc l) E := ⟨r, hr, rn, tw⟩
    have hEF : E ≠ kp K := fun e => rn (e ▸ hr.1)
    have lmk : l = m ∨ (l = k ∧ k.Prime) := by
      rcases (Nat.Prime.dvd_mul hl).1 hlc with h | h
      · rw [pow_one] at h; exact .inl ((Nat.prime_dvd_prime_iff_eq hl hm).1 h)
      · rcases hk with rfl | hk
        · exact absurd (Nat.dvd_one.1 h) hl.one_lt.ne'
        · exact .inr ⟨(Nat.prime_dvd_prime_iff_eq hl hk).1 h, hk⟩
    have he : m = 1 ∨ (m.Prime ∧ Odd m) := .inr ⟨hm, om⟩
    have card : Nat.card (Multiplicative (ZMod m) × Multiplicative (ZMod 1) × Multiplicative (ZMod k)) = m ^ 1 * k := by
      rw [Nat.card_prod, Nat.card_prod, card_m, card_m, card_m]; ring
    rcases lmk with h | ⟨h, kp'⟩
    · subst h
      obtain ⟨N, M₀, χ₁, χ₂, χ₃, g₁, -, g₃, pre, pl⟩ := build (E := E) (e := l) (b := 1) (d := k) (δ₁ := True) (δ₃ := False)
        hK KY fY gY hD hZ dz he (.inl rfl) hd (Nat.coprime_one_left _) hq fE trE gE rT hB t1 cov sE (.inr QDd)
        (fun _ => ⟨QDd, hm⟩) False.elim
      obtain ⟨L, σ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, C, hσ⟩ :=
        mainOf hFl hl hK XY KY fY gY hD hZ nD pre pl oc (Finite.equivFinOfCardEq card).symm
      let q : Multiplicative (ZMod l) × Multiplicative (ZMod 1) × Multiplicative (ZMod k) ≃ ZMod l × ZMod k :=
        { toFun := fun x => (toAdd x.1, toAdd x.2.2)
          invFun := fun y => (ofAdd y.1, 1, ofAdd y.2)
          left_inv := fun x => Prod.ext rfl (Prod.ext (ss1 _ _) rfl)
          right_inv := fun _ => rfl }
      refine ⟨L, M₀ ⊔ L, N ⊔ L, E ⊔ L, σ, c1, c2, c3, c4, c5, c6, c7, c8, fun P hP => by simpa using c9 P hP, c10, c11, c12,
        fun h => absurd hlc h, fun _ => ⟨k, _, ?_, exists_mem_gal_inf_cyclotomic_affine_neg_one C gE hEF cY g₁ g₃ q (fun g => ⟨rfl, rfl⟩) rfl σ _ hσ c5.cap⟩⟩
      rcases hk with rfl | hk
      · exact fun z => hl.one_lt.ne' (Nat.dvd_one.1 z)
      · exact fun z => km ((Nat.prime_dvd_prime_iff_eq hl hk).1 z).symm
    · subst h
      obtain ⟨N, M₀, χ₁, χ₂, χ₃, g₁, -, g₃, pre, pl⟩ := build (E := E) (e := m) (b := 1) (d := l) (δ₁ := False) (δ₃ := True)
        hK KY fY gY hD hZ dz he (.inl rfl) hd (Nat.coprime_one_left _) hq fE trE gE rT hB t1 cov sE (.inr QDd)
        False.elim (fun _ => ⟨QDd, hl⟩)
      obtain ⟨L, σ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, C, hσ⟩ :=
        mainOf hFl hl hK XY KY fY gY hD hZ nD pre pl oc (Finite.equivFinOfCardEq card).symm
      let q : Multiplicative (ZMod m) × Multiplicative (ZMod 1) × Multiplicative (ZMod l) ≃ ZMod l × ZMod m :=
        { toFun := fun x => (toAdd x.2.2, toAdd x.1)
          invFun := fun y => (ofAdd y.2, 1, ofAdd y.1)
          left_inv := fun x => Prod.ext rfl (Prod.ext (ss1 _ _) rfl)
          right_inv := fun _ => rfl }
      refine ⟨L, M₀ ⊔ L, N ⊔ L, E ⊔ L, σ, c1, c2, c3, c4, c5, c6, c7, c8, fun P hP => by simpa using c9 P hP, c10, c11, c12,
        fun h => absurd hlc h, fun _ => ⟨m, _, ?_, exists_mem_gal_inf_cyclotomic_affine_neg_one C gE hEF cY g₃ g₁ q (fun g => ⟨rfl, rfl⟩) rfl σ _ hσ c5.cap⟩⟩
      exact fun z => km ((Nat.prime_dvd_prime_iff_eq hl hm).1 z)
  · have ee : (m ^ min a 1 = 1 ∧ m ^ (a - 1) = 1 ∧ m ^ a = 1) ∨ (m ^ min a 1 = m ∧ m ^ (a - 1) = 1 ∧ m ^ a = m) ∨
        (m ^ min a 1 = m ∧ m ^ (a - 1) = m ∧ m ^ a = m * m) := by
      interval_cases a
      · simp
      · simp
      · simp [pow_two]
    have he : m ^ min a 1 = 1 ∨ ((m ^ min a 1).Prime ∧ Odd (m ^ min a 1)) := by
      rcases ee with h | h | h
      · exact .inl h.1
      · rw [h.1]; exact .inr ⟨hm, om⟩
      · rw [h.1]; exact .inr ⟨hm, om⟩
    have hb : m ^ (a - 1) = 1 ∨ ((m ^ (a - 1)).Prime ∧ Odd (m ^ (a - 1))) := by
      rcases ee with h | h | h
      · exact .inl h.2.1
      · exact .inl h.2.1
      · rw [h.2.1]; exact .inr ⟨hm, om⟩
    have cop : (m ^ (a - 1)).Coprime k := by
      refine Nat.Coprime.pow_left _ ?_
      rcases hk with rfl | hk
      · exact Nat.coprime_one_right _
      · exact (Nat.coprime_primes hm hk).2 km.symm
    have qe : ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD m ^ min a 1] := fun P hP => by
      rcases ee with h | h | h
      · rw [h.1]; exact Nat.modEq_one
      · rw [h.1]; exact hq P hP
      · rw [h.1]; exact hq P hP
    obtain ⟨N, M₀, χ₁, χ₂, χ₃, -, -, -, pre, pl⟩ := build (E := kp K) (δ₁ := False) (δ₃ := False) hK KY fY gY hD hZ dz
      he hb hd cop qe fF tF ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ rT hB t1 cov
      (fun Q _ => inf_le_right) (.inl rfl) False.elim False.elim
    have n1 : NeZero (m ^ min a 1) := ⟨pow_ne_zero _ hm.ne_zero⟩
    have n2 : NeZero (m ^ (a - 1)) := ⟨pow_ne_zero _ hm.ne_zero⟩
    have card : Nat.card (Multiplicative (ZMod (m ^ min a 1)) × Multiplicative (ZMod (m ^ (a - 1))) ×
        Multiplicative (ZMod k)) = m ^ a * k := by
      rw [Nat.card_prod, Nat.card_prod, card_m, card_m, card_m, ← mul_assoc]
      congr 1
      rcases ee with h | h | h
      · rw [h.1, h.2.1, h.2.2]; rfl
      · rw [h.1, h.2.1, h.2.2, mul_one]
      · rw [h.1, h.2.1, h.2.2]
    obtain ⟨L, σ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, -, -⟩ :=
      mainOf hFl hl hK XY KY fY gY hD hZ nD pre pl oc (Finite.equivFinOfCardEq card).symm
    have eM : M₀ = N := by
      rcases pre.two with ⟨-, e⟩ | ⟨r, hr, rn, -⟩
      · exact e
      · exact absurd (Gal_anti pre.FM hr.1) rn
    exact ⟨L, M₀ ⊔ L, N ⊔ L, kp K ⊔ L, σ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
      fun _ => ⟨sup_eq_right.2 (FK.trans (le_of_fieldTower₃ c1)), by rw [eM]⟩, fun h => absurd h hlc⟩
end PolarisedDeformation.hf
end
end
