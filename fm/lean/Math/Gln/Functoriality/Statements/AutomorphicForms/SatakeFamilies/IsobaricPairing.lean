import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
namespace IsobaricSumPairing
structure Cx (F : Type) [Field F] [NumberField F] : Prop where
  L : SatakeFamilyIdentities₂ F
  cong : ∀ (x y : Fam F) m, Iso x y → Pole x m → Pole y m
  poleAdd : ∀ (x y : Fam F) m m', Pole x m → Pole y m' → Pole (x + y) (m + m')
  p0 : Pole (0 : Fam F) 0
  pe : ∀ (x : Fam F) m, Pole x m → pord x = m
  pc : ∀ x y : Fam F, Iso x y → pord x = pord y
  cuspidalPairPoleOrder₂ : ∀ a b : Fam F, IsCuspidalFamily a → IsCuspidalFamily b → (Iso a b → Pole (hom a b) 1) ∧ (¬ Iso a b → Pole (hom a b) 0)
  one : IsCuspidalFamily (triv : Fam F)
  D : DecompositionFacts F

section
variable {F : Type} [Field F] [NumberField F]

theorem hom_zero_left (H : Cx F) (a : Fam F) : hom 0 a = 0 := by rw [H.L.homE, H.L.zeroL]
theorem hom_zero_right (H : Cx F) (a : Fam F) : hom a 0 = 0 := by rw [H.L.homE, H.L.dual0, H.L.comm, H.L.zeroL]
theorem hom_add_left (H : Cx F) (a a' b : Fam F) : hom (a + a') b = hom a b + hom a' b := by
  rw [H.L.homE, H.L.addL, ← H.L.homE, ← H.L.homE]
theorem hom_add_right (H : Cx F) (a b b' : Fam F) : hom a (b + b') = hom a b + hom a b' := by
  rw [H.L.homE, H.L.dualA, H.L.addR, ← H.L.homE, ← H.L.homE]

theorem autInd (H : Cx F) (Q : Fam F → Prop) (hI : ∀ x y, Iso x y → Q x → Q y) (h0 : Q 0)
    (hs : ∀ d a, IsCuspidalFamily d → Aut a → Q a → Q (d + a)) (a : Fam F) (ha : Aut a) : Q a := by
  obtain ⟨l, hl, e⟩ := H.D.list a ha
  have key : ∀ l : List (Fam F), (∀ d ∈ l, IsCuspidalFamily d) → Aut l.sum ∧ Q l.sum := by
    intro l
    induction l with
    | nil => intro _; simpa using And.intro H.D.zero h0
    | cons d t ih =>
      intro h
      rw [List.sum_cons]
      have h1 := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
      have h2 := h d List.mem_cons_self
      exact ⟨H.D.add _ _ (H.D.ofCusp _ h2) h1.1, hs _ _ h2 h1.1 h1.2⟩
  exact hI _ _ (H.L.symm _ _ e) (key l hl).2

theorem exPoleC (H : Cx F) (d b : Fam F) (hd : IsCuspidalFamily d) (hb : Aut b) : ∃ m, Pole (hom d b) m := by
  refine autInd H (fun b => ∃ m, Pole (hom d b) m) ?_ ?_ ?_ b hb
  · rintro x y e ⟨m, h⟩
    exact ⟨m, H.cong _ _ _ (H.L.homI _ _ _ _ (H.L.refl d) e) h⟩
  · exact ⟨0, by rw [hom_zero_right H]; exact H.p0⟩
  · rintro e a he _ ⟨m, h⟩
    rw [hom_add_right H]
    by_cases h' : Iso d e
    · exact ⟨_, H.poleAdd _ _ _ _ ((H.cuspidalPairPoleOrder₂ d e hd he).1 h') h⟩
    · exact ⟨_, H.poleAdd _ _ _ _ ((H.cuspidalPairPoleOrder₂ d e hd he).2 h') h⟩

theorem exPole (H : Cx F) (a b : Fam F) (ha : Aut a) (hb : Aut b) : ∃ m, Pole (hom a b) m := by
  refine autInd H (fun a => ∃ m, Pole (hom a b) m) ?_ ?_ ?_ a ha
  · rintro x y e ⟨m, h⟩
    exact ⟨m, H.cong _ _ _ (H.L.homI _ _ _ _ e (H.L.refl b)) h⟩
  · exact ⟨0, by rw [hom_zero_left H]; exact H.p0⟩
  · rintro e a he _ ⟨m, h⟩
    rw [hom_add_left H]
    obtain ⟨m', h'⟩ := exPoleC H e b he hb
    exact ⟨_, H.poleAdd _ _ _ _ h' h⟩

theorem pole (H : Cx F) (a b : Fam F) (ha : Aut a) (hb : Aut b) : Pole (hom a b) (homPoleOrder a b) := by
  obtain ⟨m, h⟩ := exPole H a b ha hb
  have e : homPoleOrder a b = m := H.pe _ _ h
  rw [e]; exact h

theorem iprod_add_left (H : Cx F) (a a' b : Fam F) (ha : Aut a) (ha' : Aut a') (hb : Aut b) :
    homPoleOrder (a + a') b = homPoleOrder a b + homPoleOrder a' b := by
  have h := H.poleAdd _ _ _ _ (pole H a b ha hb) (pole H a' b ha' hb)
  rw [← hom_add_left H] at h
  exact H.pe _ _ h

theorem iprod_add_right (H : Cx F) (a b b' : Fam F) (ha : Aut a) (hb : Aut b) (hb' : Aut b') :
    homPoleOrder a (b + b') = homPoleOrder a b + homPoleOrder a b' := by
  have h := H.poleAdd _ _ _ _ (pole H a b ha hb) (pole H a b' ha hb')
  rw [← hom_add_right H] at h
  exact H.pe _ _ h

theorem iprod_zero_left (H : Cx F) (a : Fam F) : homPoleOrder 0 a = 0 := by
  show pord (hom 0 a) = 0
  rw [hom_zero_left H]; exact H.pe _ _ H.p0

theorem iprod_zero_right (H : Cx F) (a : Fam F) : homPoleOrder a 0 = 0 := by
  show pord (hom a 0) = 0
  rw [hom_zero_right H]; exact H.pe _ _ H.p0

theorem ipI (H : Cx F) {a a' b b' : Fam F} (e : Iso a a') (e' : Iso b b') : homPoleOrder a b = homPoleOrder a' b' :=
  H.pc _ _ (H.L.homI _ _ _ _ e e')

theorem ipC (H : Cx F) (a b : Fam F) (ha : IsCuspidalFamily a) (hb : IsCuspidalFamily b) : homPoleOrder a b = if Iso a b then 1 else 0 := by
  split_ifs with h
  · exact H.pe _ _ ((H.cuspidalPairPoleOrder₂ a b ha hb).1 h)
  · exact H.pe _ _ ((H.cuspidalPairPoleOrder₂ a b ha hb).2 h)

theorem homPoleOrder_self (H : Cx F) (d : Fam F) (hd : IsCuspidalFamily d) : homPoleOrder d d = 1 := by
  rw [ipC H d d hd hd, if_pos (H.L.refl d)]

theorem ccSymm (H : Cx F) (d e : Fam F) (hd : IsCuspidalFamily d) (he : IsCuspidalFamily e) : homPoleOrder d e = homPoleOrder e d := by
  rw [ipC H d e hd he, ipC H e d he hd]
  by_cases h : Iso d e
  · rw [if_pos h, if_pos (H.L.symm _ _ h)]
  · rw [if_neg h, if_neg (fun h' => h (H.L.symm _ _ h'))]

theorem homPoleOrder_comm_of_cuspidal (H : Cx F) (d b : Fam F) (hd : IsCuspidalFamily d) (hb : Aut b) : homPoleOrder d b = homPoleOrder b d := by
  have hd' := H.D.ofCusp d hd
  refine autInd H (fun b => homPoleOrder d b = homPoleOrder b d) ?_ ?_ ?_ b hb
  · intro x y e h
    exact (ipI H (H.L.refl d) (H.L.symm _ _ e)).trans (h.trans (ipI H e (H.L.refl d)))
  · exact (iprod_zero_right H d).trans (iprod_zero_left H d).symm
  · intro e a he ha ih
    have he' := H.D.ofCusp e he
    rw [iprod_add_right H d e a hd' he' ha, iprod_add_left H e a d he' ha hd', ccSymm H d e hd he, ih]

theorem homPoleOrder_comm (H : Cx F) (a b : Fam F) (ha : Aut a) (hb : Aut b) : homPoleOrder a b = homPoleOrder b a := by
  refine autInd H (fun a => homPoleOrder a b = homPoleOrder b a) ?_ ?_ ?_ a ha
  · intro x y e h
    exact (ipI H (H.L.symm _ _ e) (H.L.refl b)).trans (h.trans (ipI H (H.L.refl b) e))
  · exact (iprod_zero_left H b).trans (iprod_zero_right H b).symm
  · intro d a hd ha ih
    have hd' := H.D.ofCusp d hd
    rw [iprod_add_left H d a b hd' ha hb, iprod_add_right H b d a hb hd' ha, homPoleOrder_comm_of_cuspidal H d b hd hb, ih]

theorem decomp (H : Cx F) (a : Fam F) (ha : Aut a) :
    Iso a 0 ∨ ∃ d r, IsCuspidalFamily d ∧ Aut r ∧ Iso a (d + r) := by
  refine autInd H (fun a => Iso a 0 ∨ ∃ d r, IsCuspidalFamily d ∧ Aut r ∧ Iso a (d + r)) ?_ ?_ ?_ a ha
  · rintro x y e (h | ⟨d, r, hd, hr, h⟩)
    · exact Or.inl (H.L.trans _ _ _ (H.L.symm _ _ e) h)
    · exact Or.inr ⟨d, r, hd, hr, H.L.trans _ _ _ (H.L.symm _ _ e) h⟩
  · exact Or.inl (H.L.refl _)
  · intro d a hd ha _
    exact Or.inr ⟨d, a, hd, ha, H.L.refl _⟩

theorem zeroOf (H : Cx F) (r : Fam F) (hr : Aut r) (h : ∀ d, IsCuspidalFamily d → homPoleOrder d r = 0) : Iso r 0 := by
  rcases decomp H r hr with h0 | ⟨d, s, hd, hs, e⟩
  · exact h0
  · exfalso
    have h1 := h d hd
    rw [ipI H (H.L.refl d) e, iprod_add_right H d d s (H.D.ofCusp d hd) (H.D.ofCusp d hd) hs, homPoleOrder_self H d hd] at h1
    omega

theorem occurs_of_iso_right (H : Cx F) {d x y : Fam F} (e : Iso x y) (h : IsCuspidalConstituent d x) : IsCuspidalConstituent d y := by
  obtain ⟨hd, r, hr, e'⟩ := h
  exact ⟨hd, r, hr, H.L.trans _ _ _ (H.L.symm _ _ e) e'⟩

theorem occurs_add_left (H : Cx F) {d a : Fam F} (e : Fam F) (he : Aut e) (h : IsCuspidalConstituent d a) : IsCuspidalConstituent d (e + a) := by
  obtain ⟨hd, r, hr, e'⟩ := h
  refine ⟨hd, e + r, H.D.add _ _ he hr, ?_⟩
  have h1 := H.L.addI _ _ _ _ (H.L.refl e) e'
  rwa [add_left_comm] at h1

theorem occ (H : Cx F) (d b : Fam F) (hd : IsCuspidalFamily d) (hb : Aut b) : IsCuspidalConstituent d b ↔ 0 < homPoleOrder d b := by
  have hd' := H.D.ofCusp d hd
  constructor
  · rintro ⟨_, r, hr, e⟩
    rw [ipI H (H.L.refl d) e, iprod_add_right H d d r hd' hd' hr, homPoleOrder_self H d hd]
    omega
  · refine autInd H (fun b => 0 < homPoleOrder d b → IsCuspidalConstituent d b) ?_ ?_ ?_ b hb
    · intro x y e h hp
      rw [ipI H (H.L.refl d) (H.L.symm _ _ e)] at hp
      exact occurs_of_iso_right H e (h hp)
    · intro hp
      rw [iprod_zero_right H] at hp
      omega
    · intro e a he ha ih hp
      have he' := H.D.ofCusp e he
      rw [iprod_add_right H d e a hd' he' ha, ipC H d e hd he] at hp
      by_cases h : Iso d e
      · exact ⟨hd, a, ha, H.L.addI _ _ _ _ (H.L.symm _ _ h) (H.L.refl a)⟩
      · rw [if_neg h] at hp
        exact occurs_add_left H e he' (ih (by omega))

theorem common (H : Cx F) (a b : Fam F) (ha : Aut a) (hb : Aut b) (hp : 0 < homPoleOrder a b) :
    ∃ d, IsCuspidalConstituent d a ∧ IsCuspidalConstituent d b := by
  revert hp
  refine autInd H (fun a => 0 < homPoleOrder a b → ∃ d, IsCuspidalConstituent d a ∧ IsCuspidalConstituent d b) ?_ ?_ ?_ a ha
  · intro x y e h hp
    rw [ipI H (H.L.symm _ _ e) (H.L.refl b)] at hp
    obtain ⟨d, h1, h2⟩ := h hp
    exact ⟨d, occurs_of_iso_right H e h1, h2⟩
  · intro hp
    rw [iprod_zero_left H] at hp
    omega
  · intro e a he ha ih hp
    have he' := H.D.ofCusp e he
    rw [iprod_add_left H e a b he' ha hb] at hp
    rcases Nat.eq_zero_or_pos (homPoleOrder e b) with h | h
    · obtain ⟨d, h1, h2⟩ := ih (by omega)
      exact ⟨d, occurs_add_left H e he' h1, h2⟩
    · exact ⟨e, ⟨he, a, ha, H.L.refl _⟩, (occ H e b he hb).2 h⟩

theorem disj (H : Cx F) (a b : Fam F) (ha : Aut a) (hb : Aut b) : NoCommonConstituent a b ↔ homPoleOrder a b = 0 := by
  constructor
  · intro h
    by_contra h'
    exact h (common H a b ha hb (Nat.pos_of_ne_zero h'))
  · rintro h ⟨d, h1, h2⟩
    have h3 := (occ H d b h1.1 hb).1 h2
    obtain ⟨hd, r, hr, e⟩ := h1
    rw [ipI H e (H.L.refl b), iprod_add_left H d r b (H.D.ofCusp d hd) hr hb] at h
    omega

theorem leA (H : Cx F) (a : Fam F) (ha : Aut a) : ∀ b : Fam F, Aut b →
    (∀ d, IsCuspidalFamily d → homPoleOrder d a ≤ homPoleOrder d b) → ∃ r, Aut r ∧ Iso b (a + r) := by
  refine autInd H (fun a => ∀ b : Fam F, Aut b →
    (∀ d, IsCuspidalFamily d → homPoleOrder d a ≤ homPoleOrder d b) → ∃ r, Aut r ∧ Iso b (a + r)) ?_ ?_ ?_ a ha
  · intro x y e h b hb hle
    obtain ⟨r, hr, e'⟩ := h b hb (fun d hd => by rw [ipI H (H.L.refl d) e]; exact hle d hd)
    exact ⟨r, hr, H.L.trans _ _ _ e' (H.L.addI _ _ _ _ e (H.L.refl r))⟩
  · intro b hb _
    exact ⟨b, hb, by rw [zero_add]; exact H.L.refl b⟩
  · intro e a he ha ih b hb hle
    have he' := H.D.ofCusp e he
    have h1 : 0 < homPoleOrder e b := by
      have h2 := hle e he
      rw [iprod_add_right H e e a he' he' ha, homPoleOrder_self H e he] at h2
      omega
    obtain ⟨_, s, hs, es⟩ := (occ H e b he hb).2 h1
    have h3 : ∀ d, IsCuspidalFamily d → homPoleOrder d a ≤ homPoleOrder d s := by
      intro d hd
      have hd' := H.D.ofCusp d hd
      have h2 := hle d hd
      rw [iprod_add_right H d e a hd' he' ha, ipI H (H.L.refl d) es, iprod_add_right H d e s hd' he' hs] at h2
      omega
    obtain ⟨r, hr, er⟩ := ih s hs h3
    refine ⟨r, hr, ?_⟩
    have h4 := H.L.trans _ _ _ es (H.L.addI _ _ _ _ (H.L.refl e) er)
    rwa [← add_assoc] at h4

theorem strongMultiplicityOne_iso_of_homPoleOrder_eq (H : Cx F) (a b : Fam F) (ha : Aut a) (hb : Aut b)
    (h : ∀ d, IsCuspidalFamily d → homPoleOrder d a = homPoleOrder d b) : Iso a b := by
  obtain ⟨r, hr, e⟩ := leA H a ha b hb (fun d hd => (h d hd).le)
  have h0 : Iso r 0 := by
    refine zeroOf H r hr (fun d hd => ?_)
    have h1 := h d hd
    rw [ipI H (H.L.refl d) e, iprod_add_right H d a r (H.D.ofCusp d hd) ha hr] at h1
    omega
  have h2 := H.L.trans _ _ _ e (H.L.addI _ _ _ _ (H.L.refl a) h0)
  rw [add_zero] at h2
  exact H.L.symm _ _ h2

theorem iprod_add_self (H : Cx F) (d r : Fam F) (hd : IsCuspidalFamily d) (hr : Aut r) :
    homPoleOrder (d + r) (d + r) = 1 + homPoleOrder d r + homPoleOrder r d + homPoleOrder r r := by
  have hd' := H.D.ofCusp d hd
  rw [iprod_add_left H d r _ hd' hr (H.D.add _ _ hd' hr), iprod_add_right H d d r hd' hd' hr, iprod_add_right H r d r hr hd' hr, homPoleOrder_self H d hd]
  omega

theorem selfZero (H : Cx F) (r : Fam F) (hr : Aut r) (h : homPoleOrder r r = 0) : Iso r 0 := by
  rcases decomp H r hr with h0 | ⟨d, s, hd, hs, e⟩
  · exact h0
  · exfalso
    rw [ipI H e e, iprod_add_self H d s hd hs] at h
    omega

theorem cuspidal_iff_homPoleOrder_self_eq_one (H : Cx F) (a : Fam F) (ha : Aut a) : IsCuspidalFamily a ↔ homPoleOrder a a = 1 := by
  refine ⟨homPoleOrder_self H a, fun h => ?_⟩
  rcases decomp H a ha with h0 | ⟨d, r, hd, hr, e⟩
  · rw [ipI H h0 h0, iprod_zero_left H] at h
    omega
  · rw [ipI H e e, iprod_add_self H d r hd hr] at h
    have h0 : Iso r 0 := selfZero H r hr (by omega)
    have h1 := H.L.trans _ _ _ e (H.L.addI _ _ _ _ (H.L.refl d) h0)
    rw [add_zero] at h1
    exact H.D.isoC _ _ (H.L.symm _ _ h1) hd

theorem cuspidal_iff_simple_pole (H : Cx F) (a : Fam F) (ha : Aut a) : IsCuspidalFamily a ↔ Pole (hom a a) 1 := by
  rw [cuspidal_iff_homPoleOrder_self_eq_one H a ha]
  constructor
  · intro h
    have h1 := pole H a a ha ha
    rwa [h] at h1
  · intro h
    exact H.pe _ _ h

theorem iso_of_occurs_cuspidal (H : Cx F) (d b : Fam F) (h : IsCuspidalConstituent d b) (hb : IsCuspidalFamily b) : Iso d b := by
  have hd := h.1
  have h1 := (occ H d b hd (H.D.ofCusp b hb)).1 h
  rw [ipC H d b hd hb] at h1
  by_contra h'
  rw [if_neg h'] at h1
  omega

theorem homTriv (H : Cx F) (a : Fam F) : hom triv (hom a a) = hom a a := by
  have h1 : dual (hom a a) = hom a a := by
    rw [H.L.homE, H.L.dualT, H.L.dualD, H.L.comm]
  rw [H.L.homE triv, H.L.oneL, h1]

theorem hom_self_iso_triv_add_ad (H : Cx F) (a : Fam F) (ha : IsCuspidalFamily a) (hh : Aut (hom a a)) :
    Aut (ad a) ∧ Iso (hom a a) (triv + ad a) ∧ homPoleOrder triv (ad a) = 0 := by
  obtain ⟨n, hn, hr⟩ := H.D.rankC a ha
  have hz : ∀ᶠ v in cofinite, 0 ∉ a v := (H.D.nz a (H.D.ofCusp a ha)).mono fun v h => h.1
  obtain ⟨e1, _⟩ := H.L.adE a n hr hn hz
  have hi : homPoleOrder triv (hom a a) = 1 := by
    show pord (hom triv (hom a a)) = 1
    rw [homTriv H]
    exact homPoleOrder_self H a ha
  obtain ⟨_, r, hr', er⟩ := (occ H triv (hom a a) H.one hh).2 (by omega)
  have e2 : Iso (ad a) r := H.L.cancel triv _ _ (H.L.trans _ _ _ (H.L.symm _ _ e1) er)
  have ar : Aut (ad a) := H.D.isoA r _ (H.L.symm _ _ e2) hr'
  refine ⟨ar, e1, ?_⟩
  have ht := H.D.ofCusp _ H.one
  rw [ipI H (H.L.refl triv) e1, iprod_add_right H triv triv (ad a) ht ht ar, homPoleOrder_self H triv H.one] at hi
  omega

theorem mkPairing (H : Cx F) : Pairing F where
  pole := pole H
  congr := fun _ _ _ _ e => H.pc _ _ e
  iso := fun _ _ _ _ e e' => ipI H e e'
  addL := iprod_add_left H
  addR := iprod_add_right H
  zeroL := iprod_zero_left H
  zeroR := iprod_zero_right H
  cusp := ipC H
  symm := homPoleOrder_comm H
  crit := cuspidal_iff_homPoleOrder_self_eq_one H
  critP := cuspidal_iff_simple_pole H
  occ := occ H
  common := common H
  disj := disj H
  le := fun a b ha hb h => leA H a ha b hb h
  smo := strongMultiplicityOne_iso_of_homPoleOrder_eq H
  iso_of_cuspidalConstituent := iso_of_occurs_cuspidal H
  adj := hom_self_iso_triv_add_ad H
end
end IsobaricSumPairing

theorem pair : All SatakeFamilyIdentities₂ → PairingOfPoleOrders := by
  intro hL
  unfold PairingOfPoleOrders
  intro hA hP hO hD F _ _
  obtain ⟨_, a2, a3, a4, a5, a6⟩ := hA F
  exact IsobaricSumPairing.mkPairing
    { L := hL F, cong := a2, poleAdd := a3, p0 := a4, pe := a5, pc := a6, cuspidalPairPoleOrder₂ := hP F, one := (hO F).1, D := hD F }
end TransferCuspidality
