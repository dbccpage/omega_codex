import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationsAndFamilies
section
open NumberField Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.UnitarySumPairing
variable {F : Type} [Field F] [NumberField F]

theorem aut_sum (d : TransferCuspidality.DecompositionFacts F) {ι : Type} (s : Finset ι) (t : ι → TransferCuspidality.Fam F) (h : ∀ i ∈ s, TransferCuspidality.Aut (t i)) :
    TransferCuspidality.Aut (∑ i ∈ s, t i) := by
  induction s using Finset.induction_on with
  | empty => simpa using d.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact d.add _ _ (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem homPoleOrder_sum_right (d : TransferCuspidality.DecompositionFacts F) (p : TransferCuspidality.Pairing F) {ι : Type} (s : Finset ι) (t : ι → TransferCuspidality.Fam F) (x : TransferCuspidality.Fam F)
    (hx : TransferCuspidality.Aut x) (h : ∀ i ∈ s, TransferCuspidality.Aut (t i)) : TransferCuspidality.homPoleOrder x (∑ i ∈ s, t i) = ∑ i ∈ s, TransferCuspidality.homPoleOrder x (t i) := by
  induction s using Finset.induction_on with
  | empty => simpa using p.zeroR x
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, TransferCuspidality.Aut (t i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, p.addR _ _ _ hx (h a (Finset.mem_insert_self _ _)) (aut_sum d s t h'),
      ih h']

theorem homPoleOrder_sum_left (d : TransferCuspidality.DecompositionFacts F) (p : TransferCuspidality.Pairing F) {ι : Type} (s : Finset ι) (t : ι → TransferCuspidality.Fam F) (x : TransferCuspidality.Fam F)
    (hx : TransferCuspidality.Aut x) (h : ∀ i ∈ s, TransferCuspidality.Aut (t i)) : TransferCuspidality.homPoleOrder (∑ i ∈ s, t i) x = ∑ i ∈ s, TransferCuspidality.homPoleOrder (t i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using p.zeroL x
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, TransferCuspidality.Aut (t i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, p.addL _ _ _ (h a (Finset.mem_insert_self _ _)) (aut_sum d s t h') hx,
      ih h']

theorem rank_sum (l : TransferCuspidality.SatakeFamilyIdentities₂ F) {ι : Type} (s : Finset ι) (t : ι → TransferCuspidality.Fam F) (m : ι → ℕ)
    (h : ∀ i ∈ s, TransferCuspidality.Rank (t i) (m i)) : TransferCuspidality.Rank (∑ i ∈ s, t i) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun v => by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact l.rankAdd _ _ _ _ (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isCuspidalConstituent_of_iso_right (l : TransferCuspidality.SatakeFamilyIdentities₂ F) {d x y : TransferCuspidality.Fam F} (h : TransferCuspidality.IsCuspidalConstituent d x) (e : TransferCuspidality.Iso x y) : TransferCuspidality.IsCuspidalConstituent d y := by
  obtain ⟨c, r, ar, i⟩ := h
  exact ⟨c, r, ar, l.trans _ _ _ (l.symm _ _ e) i⟩

theorem isCuspidalConstituent_sum_iff (d : TransferCuspidality.DecompositionFacts F) (p : TransferCuspidality.Pairing F) {r : ℕ} (t : Fin r → TransferCuspidality.Fam F) (hc : ∀ i, TransferCuspidality.IsCuspidalFamily (t i))
    {x : TransferCuspidality.Fam F} (cx : TransferCuspidality.IsCuspidalFamily x) : TransferCuspidality.IsCuspidalConstituent x (∑ i, t i) ↔ ∃ i, TransferCuspidality.Iso x (t i) := by
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin r)), TransferCuspidality.Aut (t i) := fun i _ => d.ofCusp _ (hc i)
  rw [p.occ _ _ cx (aut_sum d _ t ha), homPoleOrder_sum_right d p _ t x (d.ofCusp _ cx) ha, Finset.sum_pos_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    refine ⟨i, ?_⟩
    rw [p.cusp _ _ cx (hc i)] at hi
    by_contra h
    simp [h] at hi
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [p.cusp _ _ cx (hc i), if_pos hi]
    exact Nat.one_pos

theorem card_le (d : TransferCuspidality.DecompositionFacts F) (l : TransferCuspidality.SatakeFamilyIdentities₂ F) (p : TransferCuspidality.Pairing F) {r : ℕ} (t : Fin r → TransferCuspidality.Fam F)
    (hc : ∀ i, TransferCuspidality.IsCuspidalFamily (t i)) : r ≤ TransferCuspidality.homPoleOrder (∑ i, t i) (∑ i, t i) := by
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin r)), TransferCuspidality.Aut (t i) := fun i _ => d.ofCusp _ (hc i)
  rw [homPoleOrder_sum_left d p _ t _ (aut_sum d _ t ha) ha]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin r)), 1 ≤ TransferCuspidality.homPoleOrder (t i) (∑ j, t j) := fun i hi => by
    rw [homPoleOrder_sum_right d p _ t _ (ha i hi) ha]
    have h2 : TransferCuspidality.homPoleOrder (t i) (t i) = 1 := by rw [p.cusp _ _ (hc i) (hc i), if_pos (l.refl _)]
    rw [← h2]
    exact Finset.single_le_sum (f := fun j => TransferCuspidality.homPoleOrder (t i) (t j)) (fun _ _ => Nat.zero_le _) hi
  calc r = ∑ _i : Fin r, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum h1

theorem cusp_par (d : TransferCuspidality.DecompositionFacts F) (r0 : SatakeFamilyBasicsOver F) {n : ℕ} {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (u : IsUnitaryCuspidal π) (h : Par π a) :
    TransferCuspidality.IsCuspidalFamily a := by
  obtain ⟨a', p', c', _⟩ := r0.ex _ π u
  exact d.isoC _ _ ((r0.uniq _ π a' a u p').1 h) c'

theorem unpack {rec : LocalCorrespondence.Rec} (r0 : SatakeFamilyBasicsOver F) (r1 : ParameterFamilyComparisonOver rec F) {n r : ℕ} {m : Fin r → ℕ} {τ : ∀ i, AutomorphicRepresentation.Rep F (m i)}
    {ψ : AutomorphicRepresentation.Fam F n} (hI : ψ.IsIsobaricSum rec τ fun _ => 0) : ∃ t : Fin r → TransferCuspidality.Fam F, (∀ i, IsUnitaryCuspidal (τ i)) ∧ (∀ i, Par (τ i) (t i)) ∧
      (∀ i, TransferCuspidality.IsCuspidalFamily (t i)) ∧ (∀ i, TransferCuspidality.Rank (t i) (m i)) ∧ Eig ψ (∑ i, t i) := by
  have hu : ∀ i, IsUnitaryCuspidal (τ i) := fun i => by
    obtain ⟨φ, h, _⟩ := hI.1
    exact ⟨(h i).1, (r0.expo _ _).1 (hI.2 i)⟩
  choose t hp hc hr using fun i => r0.ex _ (τ i) (hu i)
  exact ⟨t, hu, hp, hc, hr, r1.eigS _ _ _ _ _ _ hI hp⟩

end TransferCuspidality.R.UnitarySumPairing
namespace TransferCuspidality.R
open UnitarySumPairing

theorem rd3 : TransferCuspidality.CuspidalityInputs → SatakeFamilyBasics → ParameterFamilyComparison → UnitarySumMembersCuspidality := fun kit h0 h1 a ε rec hL F _ _ n ψ b hU hE => by
  have r0 : SatakeFamilyBasicsOver F := h0 F
  have r1 : ParameterFamilyComparisonOver rec F := h1 a ε rec hL F
  have d := kit.dec F
  have p := kit.pr F
  have l := kit.l0 F
  obtain ⟨r, m, τ, hI⟩ := hU
  obtain ⟨t, hu, hp, hc, hr, hs⟩ := unpack r0 r1 hI
  have hb : TransferCuspidality.Iso (∑ i, t i) b := (r1.eigU _ ψ _ _ hs).1 hE
  have hA : TransferCuspidality.Aut (∑ i, t i) := aut_sum d _ t fun i _ => d.ofCusp _ (hc i)
  have hn : n = ∑ i, m i := by
    have hv : ∃ _v : Pl F, True := by
      by_contra h
      exact l.inf (Filter.Eventually.of_forall fun v => h ⟨v, trivial⟩)
    obtain ⟨v, _⟩ := hv
    obtain ⟨φ, _, h2, _⟩ := hI.1
    exact (h2 v).1
  refine ⟨d.isoA _ _ hb hA, ?_, ?_, ?_, ?_⟩
  · rw [hn]
    exact l.rankI _ _ _ hb (rank_sum l _ t m fun i _ => hr i)
  · intro l' D x hD hP
    constructor
    · rintro ⟨r', m', τ', hI', i, hS⟩
      obtain ⟨t', hu', hp', hc', _, hs'⟩ := unpack r0 r1 hI'
      have hb' : TransferCuspidality.Iso (∑ i, t' i) b := (r1.eigU _ ψ _ _ hs').1 hE
      have hi : TransferCuspidality.Iso (t' i) x := (r0.same _ _ _ _ _ _ (hu' i) hD (hp' i) hP).1 hS
      exact isCuspidalConstituent_of_iso_right l ((isCuspidalConstituent_sum_iff d p t' hc' (cusp_par d r0 hD hP)).2 ⟨i, l.symm _ _ hi⟩) hb'
    · intro ho
      obtain ⟨i, hi⟩ := (isCuspidalConstituent_sum_iff d p t hc ho.1).1 (isCuspidalConstituent_of_iso_right l ho (l.symm _ _ hb))
      exact ⟨r, m, τ, hI, i, (r0.same _ _ _ _ _ _ (hu i) hD (hp i) hP).2 (l.symm _ _ hi)⟩
  · rintro l' D ⟨r', m', τ', hI', i, ⟨rfl, hV⟩⟩
    obtain ⟨t', hu', _⟩ := unpack r0 r1 hI'
    exact ⟨τ' i, hu' i, hV, r', m', τ', hI', i, rfl, rfl⟩
  · intro P x hP hPx
    constructor
    · rintro ⟨_, hR⟩
      exact l.symm _ _ ((r1.eigU _ ψ _ _ hE).1 (r1.eigR _ P ψ x hP hR hPx))
    · intro hi
      have hC : TransferCuspidality.IsCuspidalFamily (∑ i, t i) := d.isoC _ _ (l.trans _ _ _ hi (l.symm _ _ hb)) (cusp_par d r0 hP hPx)
      have e1 := (p.crit _ hA).1 hC
      have hr1 : r = 1 := by
        have h2 := card_le d l p t hc
        rcases Nat.eq_zero_or_pos r with h0' | h0'
        · subst h0'
          simp only [Finset.univ_eq_empty, Finset.sum_empty] at e1
          rw [p.zeroL] at e1
          omega
        · omega
      obtain ⟨P', hP'⟩ := r1.single _ _ _ _ _ hI hr1
      obtain ⟨a', pa', _, _⟩ := r0.ex _ P' hP'.1
      have e2 : TransferCuspidality.Iso b a' := (r1.eigU _ ψ _ _ hE).1 (r1.eigR _ P' ψ a' hP'.1 hP'.2 pa')
      have e3 : Par P a' := (r0.uniq _ P x a' hP hPx).2 (l.trans _ _ _ hi e2)
      have e4 : P = P' := r0.eq _ P P' a' hP hP'.1 e3 pa'
      rw [e4]
      exact hP'

end TransferCuspidality.R
end
end
section
open NumberField Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.UnitarySumMembers
variable {F : Type} [Field F] [NumberField F]

def R3 (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F] : Prop := ∀ n (ψ : AutomorphicRepresentation.Fam F n) b, USum rec ψ → Eig ψ b →
  TransferCuspidality.Aut b ∧ TransferCuspidality.Rank b n ∧
  (∀ l (D : AutomorphicRepresentation.Rep F l) d, IsUnitaryCuspidal D → Par D d → (Member rec D ψ ↔ TransferCuspidality.IsCuspidalConstituent d b)) ∧
  (∀ l (D : AutomorphicRepresentation.Rep F l), Member rec D ψ → ∃ D' : AutomorphicRepresentation.Rep F l, IsUnitaryCuspidal D' ∧ D'.V = D.V ∧ Member rec D' ψ) ∧
  ∀ (P : AutomorphicRepresentation.Rep F n) p, IsUnitaryCuspidal P → Par P p → (IsCuspidalWithParameters rec P ψ ↔ TransferCuspidality.Iso p b)

theorem isCuspidalConstituent_of_iso_left (d : TransferCuspidality.DecompositionFacts F) (l : TransferCuspidality.SatakeFamilyIdentities₂ F) {x y b : TransferCuspidality.Fam F} (h : TransferCuspidality.IsCuspidalConstituent x b) (e : TransferCuspidality.Iso x y) : TransferCuspidality.IsCuspidalConstituent y b := by
  obtain ⟨c, r, ar, i⟩ := h
  exact ⟨d.isoC _ _ e c, r, ar, l.trans _ _ _ i (l.addI _ _ _ _ e (l.refl _))⟩

theorem unitarySum_of_member {rec : LocalCorrespondence.Rec} {n l : ℕ} {D : AutomorphicRepresentation.Rep F l} {ψ : AutomorphicRepresentation.Fam F n} (h : Member rec D ψ) : USum rec ψ := by
  obtain ⟨r, m, τ, hI, _⟩ := h
  exact ⟨r, m, τ, hI⟩

theorem par_rank {n : ℕ} {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (h : Par π a) : TransferCuspidality.Rank a n := h.mono fun _ hv => hv.1

theorem gen {rec : LocalCorrespondence.Rec} (d : TransferCuspidality.DecompositionFacts F) (r0 : SatakeFamilyBasicsOver F) (r1 : ParameterFamilyComparisonOver rec F) (r3 : R3 rec F) {N : ℕ}
    (T : AutomorphicRepresentation.Fam F N → Prop) (x : TransferCuspidality.Fam F) (hE : ∀ ψ, T ψ → Eig ψ x) (hex : ∃ ψ, T ψ ∧ USum rec ψ) (hr : TransferCuspidality.Rank x N) :
    TransferCuspidality.Aut x ∧
    (∀ (P : AutomorphicRepresentation.Rep F N) p, IsUnitaryCuspidal P → Par P p → ((∃ ψ, T ψ ∧ IsCuspidalWithParameters rec P ψ) ↔ TransferCuspidality.Iso p x)) ∧
    ((∃ P : AutomorphicRepresentation.Rep F N, ∃ ψ, T ψ ∧ IsCuspidalWithParameters rec P ψ) ↔ TransferCuspidality.IsCuspidalFamily x) ∧
    (∀ l (D : AutomorphicRepresentation.Rep F l) y, IsUnitaryCuspidal D → Par D y → ((∃ ψ, T ψ ∧ Member rec D ψ) ↔ TransferCuspidality.IsCuspidalConstituent y x)) ∧
    ∀ l (D : AutomorphicRepresentation.Rep F l), (∃ ψ, T ψ ∧ Member rec D ψ) →
      ∃ (D' : AutomorphicRepresentation.Rep F l) (y : TransferCuspidality.Fam F), IsUnitaryCuspidal D' ∧ D'.V = D.V ∧ Par D' y ∧ TransferCuspidality.IsCuspidalConstituent y x := by
  obtain ⟨ψ₀, hT₀, hU₀⟩ := hex
  have R := r3 _ ψ₀ x hU₀ (hE _ hT₀)
  have key : ∀ (P : AutomorphicRepresentation.Rep F N) p, IsUnitaryCuspidal P → Par P p → ((∃ ψ, T ψ ∧ IsCuspidalWithParameters rec P ψ) ↔ TransferCuspidality.Iso p x) := fun P p u h => by
    constructor
    · rintro ⟨ψ, hT, _, hR⟩
      exact ((r1.eigU _ ψ _ _ (r1.eigR _ P ψ p u hR h)).1 (hE ψ hT))
    · intro hi
      exact ⟨ψ₀, hT₀, (R.2.2.2.2 P p u h).2 hi⟩
  refine ⟨R.1, key, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨P, hP⟩
      have u : IsUnitaryCuspidal P := by
        obtain ⟨_, _, h, _⟩ := hP
        exact h
      obtain ⟨p, hp, hc, _⟩ := r0.ex _ P u
      exact d.isoC _ _ ((key P p u hp).1 hP) hc
    · intro hc
      obtain ⟨P, u, hp⟩ := r0.up _ x hc hr
      exact ⟨P, (key P x u hp).2 ((r0.uniq _ P x x u hp).1 hp)⟩
  · intro l D y u h
    constructor
    · rintro ⟨ψ, hT, hM⟩
      exact ((r3 _ ψ x (unitarySum_of_member hM) (hE ψ hT)).2.2.1 _ D y u h).1 hM
    · intro ho
      exact ⟨ψ₀, hT₀, (R.2.2.1 _ D y u h).2 ho⟩
  · rintro l D ⟨ψ, hT, hM⟩
    have R' := r3 _ ψ x (unitarySum_of_member hM) (hE ψ hT)
    obtain ⟨D', u, hV, hM'⟩ := R'.2.2.2.1 _ D hM
    obtain ⟨y, hy, _, _⟩ := r0.ex _ D' u
    exact ⟨D', y, u, hV, hy, (R'.2.2.1 _ D' y u hy).1 hM'⟩

end TransferCuspidality.R.UnitarySumMembers
namespace TransferCuspidality.R
open UnitarySumMembers

theorem rd4 : TransferCuspidality.CuspidalityInputs → SatakeFamilyBasics → ParameterFamilyComparison → TransferEigenvalues → UnitarySumMembersCuspidality → SingleTransfers := fun kit h0 h1 h2 h3 a ε rec hL F _ _ hF => by
  have r0 : SatakeFamilyBasicsOver F := h0 F
  have r1 : ParameterFamilyComparisonOver rec F := h1 a ε rec hL F
  have r2 : TransferEigenvaluesOver rec F := h2 a ε rec hL F hF
  have r3 : R3 rec F := h3 a ε rec hL F
  have d := kit.dec F
  have l := kit.l0 F
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π α β k u p
    obtain ⟨hex, hE⟩ := r2.sym π α β k u p
    have g := gen d r0 r1 r3 (fun ψ => SymOf rec k π ψ) (TransferCuspidality.sym α β k) hE hex ((kit.l3 F).rank α β k)
    refine ⟨g.2.1, g.2.2.1, ?_, ?_⟩
    · rintro ⟨χ, ψ, hS, hM⟩
      obtain ⟨D', x, _, _, px, ho⟩ := g.2.2.2.2 _ χ ⟨ψ, hS, hM⟩
      obtain ⟨c, _, hc⟩ := d.rank1 x (d.ofCusp _ ho.1) (par_rank px)
      exact ⟨c, isCuspidalConstituent_of_iso_left d l ho hc⟩
    · rintro ⟨c, ho⟩
      obtain ⟨χ, uχ, pχ⟩ := r0.up 1 (TransferCuspidality.sing c) ho.1 (l.rankS c)
      obtain ⟨ψ, hS, hM⟩ := (g.2.2.2.1 _ χ (TransferCuspidality.sing c) uχ pχ).2 ho
      exact ⟨χ, ψ, hS, hM⟩
  · intro n n' π π' x x' u u' p p'
    have hE : ∀ ψ, TenOf rec π π' ψ → Eig ψ (TransferCuspidality.tensorSatake x x') := by
      rintro ψ ⟨φ, φ', hR, hR', hT⟩
      exact r1.eigT _ _ φ φ' ψ x x' hT (r1.eigR _ π φ x u hR p) (r1.eigR _ π' φ' x' u' hR' p')
    refine ⟨?_, fun hc => ?_⟩
    · rintro ⟨ψ, hT, hM⟩
      have R := r3 _ ψ _ (unitarySum_of_member hM) (hE ψ hT)
      exact ⟨R.1, (R.2.2.1 _ π x u p).1 hM⟩
    · have g := gen d r0 r1 r3 (fun ψ => TenOf rec π π' ψ) (TransferCuspidality.tensorSatake x x') hE (r2.ten n n' π π' u u' hc)
        (l.rank_tensorSatake _ _ _ _ (par_rank p) (par_rank p'))
      exact ⟨g.2.1, g.2.2.1, g.2.2.2.1 _ π x u p⟩
  · intro K _ _ _ hK n π x u p
    have r0K : SatakeFamilyBasicsOver K := h0 K
    have r1K : ParameterFamilyComparisonOver rec K := h1 a ε rec hL K
    have r3K : R3 rec K := h3 a ε rec hL K
    have dK := kit.dec K
    obtain ⟨hex, hE⟩ := r2.res K hK n π x u p
    have g := gen dK r0K r1K r3K (fun ψ => ResOf rec π ψ) (TransferCuspidality.bc K x) hE hex ((kit.l1 F K).rank_baseChangeSatake _ _ (par_rank p))
    refine ⟨g.1, g.2.1, g.2.2.1, ?_, ?_⟩
    · rintro ⟨ψ, o, hR, ho1, hM⟩
      obtain ⟨D', y, u', hV, py, ho⟩ := g.2.2.2.2 _ o ⟨ψ, hR, hM⟩
      have hone : IsOne D' := ⟨rfl, hV ▸ ho1.2⟩
      exact isCuspidalConstituent_of_iso_left dK (kit.l0 K) ho ((r0K.one _ D' y u' py).1 hone)
    · intro ho
      have hr : TransferCuspidality.Rank (TransferCuspidality.triv : TransferCuspidality.Fam K) 1 := Filter.Eventually.of_forall fun v => by simp [TransferCuspidality.triv]
      obtain ⟨o, uo, po⟩ := r0K.up 1 TransferCuspidality.triv ho.1 hr
      obtain ⟨ψ, hR, hM⟩ := (g.2.2.2.1 _ o TransferCuspidality.triv uo po).2 ho
      exact ⟨ψ, o, hR, (r0K.one _ o TransferCuspidality.triv uo po).2 ((kit.l0 K).refl _), hM⟩
  · intro K _ _ _ hK n π x u p
    obtain ⟨hex, hE⟩ := r2.ind K hK n π x u p
    have hr : TransferCuspidality.Rank (TransferCuspidality.automorphicInductionSatake F x) (n * Module.finrank F K) := (kit.l1 F K).rank_induction _ _ (par_rank ((h0 K).uniq _ π x x u p |>.2 ((kit.l0 K).refl _)))
    have g := gen d r0 r1 r3 (fun ψ => IndOf rec π ψ) (TransferCuspidality.automorphicInductionSatake F x) (hE _) hex hr
    refine ⟨g.1, ?_, g.2.2.1⟩
    intro l' P y uP pP
    constructor
    · rintro ⟨ψ, hI, _, hR⟩
      exact (r1.eigU _ ψ _ _ (r1.eigR _ P ψ y uP hR pP)).1 (hE _ ψ hI)
    · intro hi
      have e : l' = n * Module.finrank F K := d.rankU y _ _ (par_rank pP) (l.rankI _ _ _ (l.symm _ _ hi) hr)
      subst e
      exact (g.2.1 P y uP pP).2 hi

end TransferCuspidality.R
end
end
