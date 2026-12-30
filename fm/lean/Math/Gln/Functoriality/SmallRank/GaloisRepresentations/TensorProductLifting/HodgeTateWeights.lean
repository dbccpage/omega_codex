import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1

lemma isSupercuspidalAt_of_depthZeroType {n : ℕ} {K : Fld} [NumberField K] (hLo : PolarisedDeformation.K.Lo) {π : Cusp K (Fin n)} {P : Ideal Zb}
    (n0 : 0 < n) (fd : Fd K) (u : π.Unitary) {e : ℕ} {ϑ : G → ℂˣ} (h : IsDepthZeroSupercuspidalType π P e ϑ) : IsSupercuspidalAt₂ π P :=
  (hLo n K π P n0 fd u).2.2.2.2.2.2.2.2.1 e ϑ h

lemma disj_trans {K K₁ Mt X : Fld} (a : LinearlyDisjointFromGalois K K₁ X) (b : LinearlyDisjointFromGalois K₁ Mt X) : LinearlyDisjointFromGalois K Mt X := fun g hg => by
  obtain ⟨h, hh, x⟩ := a g hg
  obtain ⟨h', hh', y⟩ := b h hh
  exact ⟨h', hh', by simpa [mul_assoc] using mul_mem y x⟩

lemma disj_mono {K K₁ X X' : Fld} (a : LinearlyDisjointFromGalois K K₁ X') (h : X ≤ X') : LinearlyDisjointFromGalois K K₁ X := fun g hg => by
  obtain ⟨h', hh, x⟩ := a g hg
  exact ⟨h', hh, Gal_anti h x⟩

lemma galOver_sup {F K X : Fld} (hK : CM F K) (hF : F = kp K) (gX : GalOver ⊥ X) (hX : F ≤ X ⊔ K) :
    GalOver F (X ⊔ K) := by
  subst hF
  exact ⟨hX, fun g hg h hh => mem_Gal_sup.2 ⟨gX.2 g (Gal_bot g) h (Gal_sup_le_left hh),
    conj_mem_gal_of_cm_kp hK hg (Gal_sup_le_right hh)⟩⟩

lemma le_of_reflTransGen_odd_step {a b : Fld} (h : Relation.ReflTransGen (fun a b => ∃ d, Odd d ∧ Step d a b) a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => obtain ⟨d, -, s⟩ := s; exact ih.trans s.2.2.2.1

lemma harrisFields_base_le_top {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} (h : HarrisFields c L M Mt L₂ σ) : L ≤ Mt := by
  have a : L ≤ L₂ := by
    rcases h.two with ⟨rfl, -⟩ | ⟨s, -⟩
    · exact le_rfl
    · exact s.2.2.2.1
  exact a.trans (le_of_reflTransGen_odd_step h.twr)

variable {l : ℕ} [Fact l.Prime]

lemma polarisedExponent_of_le {n e : ℕ} {K L : Fld} {r : Rep n (Ol l)} (hK : CM (kp K) K) (hL : CM (kp L) L) (h : K ≤ L)
    (p : Pol (kp K) K (eps l) (gen r)) (he : 2 * e = n - 1) : IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen r) :=
  fun s hs hn g hg => by
    rw [he]
    exact p s (Gal_anti (maximalReal_mono h) hs) (not_gal hK hL h hs hn) g (Gal_anti h hg)

theorem _root_.PolarisedDeformation.M.htw (hFl : K.Fl) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility)
    (hSim : K.Sim) (hFill : H.Fill) (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hIm : H.ImUp)
    (hL1 : L1) : M.Htw := by
  intro l n m k a _ K _ ι π r D hn hm m2 mn hk ok km kn a2 an la dg kD fm att ss P hP hlP
  have rg := fm.rg
  obtain ⟨dv, two, hq⟩ := dg
  have on := rg.odd
  have n1 := rg.one
  have fdK := rg.fd
  have n0 : 0 < n := by omega
  have hU := rg.conjSelfDual₂.1
  have mo : Odd m := hm.odd_of_ne_two m2
  have oc : Odd (m ^ a * k) := mo.pow.mul ok
  have lp : l.Prime := Fact.out
  obtain ⟨X, fX, gX, KX, -, -, up⟩ := hIm l n K r fdK att.1
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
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
  obtain ⟨K₁, t1, f1, -, dj1, s1⟩ := enlarge hFl fdK fX gX' hS inv
  have le1 := le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := f1.1.fd
  have : NumberField K₁ := nf K₁
  obtain ⟨T, rT, tT, cT⟩ := reps_of hFl f1.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  have dv1 : IsSplitPlaceSetAwayFromEll l K₁ D := ⟨dv.max, fun P h => (s1 P (.inl h)).1, dv.ne, ⟨B₀, hB₀⟩, fun P h g hg =>
    dv.inv P h g (Gal_anti (maximalReal_mono le1) hg)⟩
  have lk1 : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, loc K P ≤ Gal K₁ := fun P h =>
    (s1 P h).2 ▸ loc_le
  have q1 : ∀ P ∈ D, GaloisComparison.qq K₁ P = GaloisComparison.qq K P := fun P h =>
    residueCard_eq_of_split₂ le1 (dv.max P h) (lk1 P (.inl h))
  obtain ⟨e', he'⟩ : ∃ e', e' = (n * (m ^ a * k) - 1) / 2 - (n - 1) / 2 := ⟨_, rfl⟩
  have hE : hf n + e' = hf (n * (m ^ a * k)) := by
    have : n ≤ n * (m ^ a * k) := Nat.le_mul_of_pos_right _ oc.pos
    have : (n - 1) / 2 + e' = (n * (m ^ a * k) - 1) / 2 := by omega
    exact_mod_cast this
  obtain ⟨w, hw⟩ : ∃ w : Fin (m ^ a * k) → ℤ, ∀ j, w j = e' + j - hf (m ^ a * k) := ⟨_, fun _ => rfl⟩
  choose θe hθ using fun b : ℤ => exists_eps (l := l) b
  have rr : ∀ Q, IsRep (loc K₁ Q) r := fun Q => att.1.mono (loc_le.trans (Gal_anti le1))
  have sim0 : ∀ Q ∈ T, ∀ b : ℤ, IsRep (loc K₁ Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K₁ Q (c1 (θe b)) (fun _ => {b}) := fun Q h b =>
    (hSim l n n K₁ Q r r ⟨inferInstance, (tT Q h).1, (tT Q h).2⟩ (rr Q) (rr Q)).2.2.2.2.2.1 b (θe b) (hθ b)
  have hout : ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K₁) T Q) := fun Q hm' =>
    ⟨fun h => cT Q ⟨hm', h⟩, fun h => by
      obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
      exact nat_mem_smul.2 (tT Q' hQ').2⟩
  obtain ⟨P₀, h0, -⟩ := id two
  obtain ⟨L, M, Mt, L₂, _, σ, θ, W, χ, tL, -, dj2, dj3, har, sL, -, -, -, rich, hD, -, hb⟩ := hFill l m k a e' false K₁
    (X ⊔ K₁) ι D ∅ T (fun _ => w) (fun _ _ j _ => w j) (fun _ _ j => θe (w j)) hm m2 hk ok km a2 la f1
    (fd_sup fX inferInstance) (galOver_sup f1.1 rfl gX (inf_le_left.trans le_sup_right)) dv1
    (fun Q h => by
      rw [q1 Q h]
      exact (hq Q h).of_dvd (Dvd.dvd.mul_left (dvd_pow_self m (by omega)) 4))
    kD ⟨_, h0⟩ ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩ (by simp) rT hout
    (fun Q h => (s1 Q (.inr (tT Q h))).1) (fun _ => w_sym oc hw) (fun _ _ _ _ _ => rfl)
    (fun _ Q h j => ⟨(sim0 Q h _).1, (sim0 Q h _).2.1, (sim0 Q h _).2.2, fun _ _ => rfl⟩)
  obtain ⟨fil, imw, -⟩ := hb true
  have fL := har.fdL
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := nf L
  have le2 := le_of_fieldTower₃ tL
  have leL := le1.trans le2
  have leM : Gal Mt ≤ Gal L := har.cap ▸ inf_le_left.trans (Gal_anti har.le)
  have tKL : FieldTower₃ K L := t1.trans tL
  have sK : ∀ Q : Ideal Zb, (Q ∈ D ∨ (Q.IsMaximal ∧ (l : Zb) ∈ Q)) → loc K Q ≤ Gal L := fun Q h =>
    (s1 Q h).2 ▸ sL Q (h.imp id fun x => ⟨x.1, x.2, rfl⟩)
  have scD : ∀ Q ∈ D, IsSupercuspidalAt₂ π Q := fun Q h => by
    obtain ⟨_, _, _, _, _, ty⟩ := fm.ty Q h
    exact isSupercuspidalAt_of_depthZeroType hLo n0 fdK hU ty
  obtain ⟨πL, uL, bc⟩ := hBc n K L π P₀ n0 fdK tKL hU (scD _ h0) (sK P₀ (.inl h0))
  obtain ⟨-, uC, -, -, -, uA, uP⟩ := hUp n K L π πL fdK tKL hU uL bc
  have aL : IsAttachedIntegerExponent πL ι (hf n) r := ((hAt l n K ι π (hf n) r n0 hU att).1 L πL leL).1 bc
  have cmp : Cmp π ι r := (hG l n K ι π P₀ rg (dv.spl _ h0) (scD _ h0) (dv.ne _ h0)).1 r att ss
  have pw : (m ^ (a - 1) * k).Coprime n := by
    refine Nat.Coprime.mul_left ?_ ?_
    · rcases (by omega : a - 1 = 0 ∨ a = 2) with z | z
      · simp [z]
      · subst z
        simpa using (Nat.coprime_primes hm hn).2 (an rfl).symm
    · rcases hk with rfl | hk
      · simp
      · exact (Nat.coprime_primes hk hn).2 kn
  have pf : m ^ (a - 1) * k ≠ 0 := (mul_pos (pow_pos hm.pos _) ok.pos).ne'
  have mb : ∀ e, PrimeOrderBound n < e → m ^ min a 1 < e := fun e h => by
    have a1 : m ^ min a 1 ≤ m := by
      rcases Nat.eq_zero_or_pos a with rfl | z
      · rw [Nat.zero_min, pow_zero]; exact hm.pos
      · simp [show min a 1 = 1 by omega]
    have a2 : n ^ 2 < 23 ^ n ^ 2 := Nat.lt_pow_self (by norm_num)
    have a3 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    have a4 : 23 ^ n ^ 2 ≤ PrimeOrderBound n := le_max_right _ _
    omega
  have tyD : ∀ Q ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType πL Q e₀ ϑ ∧ Tm Mt Q e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt Q : ZMod e₀) = n ∧ InT ι L Q r (charPowerOrbit n (GaloisComparison.qq L Q) ϑ) ∧ TyG ι L Q r e₀ ∧
      TyG ι Mt Q r e₀ := fun Q hQ => by
    obtain ⟨e, ϑ, ep, Je, el, ty⟩ := fm.ty Q hQ
    have mQ := dv.max Q hQ
    have lQ := dv.ne Q hQ
    obtain ⟨P', hP', -, far⟩ := two_far two mQ
    obtain ⟨tm, cp, od, pu⟩ := id ty
    have sQ := sK Q (.inl hQ)
    have qL : GaloisComparison.qq L Q = GaloisComparison.qq K Q := residueCard_eq_of_split₂ leL mQ sQ
    have iL := inertia_inf_gal_eq_of_decomposition_le leL sQ
    have inK : InT ι K Q r (charPowerOrbit n (GaloisComparison.qq K Q) ϑ) := ((hGt l n K ι π r Q P' rg att (dv.spl _ hP')
      (scD _ hP') (dv.ne _ hP') far ss mQ lQ).1 _ pu).1
    have inL : InT ι L Q r (charPowerOrbit n (GaloisComparison.qq L Q) ϑ) := by
      rw [qL]; unfold InT; rw [iL]; exact inK
    have tmL : Tm L Q e ϑ := by unfold Tm; rw [iL]; exact tm
    obtain ⟨qM, ix⟩ := hD Q hQ
    rw [inertia_inf_gal_eq_of_decomposition_le le1 (lk1 Q (.inl hQ))] at ix
    rw [q1 Q hQ] at qM
    have inertiaMem : Ine Q ⊓ Gal Mt ≤ Ine Q ⊓ Gal K := inf_le_inf_left _ (leM.trans (Gal_anti leL))
    have tmM : Tm Mt Q e ϑ := tameType_of_relIndex_lt tm ep inertiaMem (by rw [ix]; exact (pow_pos hm.pos _).ne')
      (by rw [ix]; exact mb e Je)
    have odL : orderOf (GaloisComparison.qq L Q : ZMod e) = n := by rw [qL]; exact od
    have odM : orderOf (GaloisComparison.qq Mt Q : ZMod e) = n := by
      rw [qM]; push_cast
      rw [orderOf_pow' _ pf, od, Nat.Coprime.gcd_eq_one pw.symm, Nat.div_one]
    have inM : InT ι Mt Q r (charPowerOrbit n (GaloisComparison.qq Mt Q) ϑ) := by
      rw [qM]; exact int_pow inK inertiaMem (fun g hg => tm.2.2.1 g (inertiaMem hg)) od pw n0
    exact ⟨e, ϑ, (Nat.prime_dvd_prime_iff_eq lp ep).not.2 (Ne.symm el),
      ((uP Q).2.2.2.2.2.2.2.1 e ϑ ty).1 tmL odL, tmM, odM, inL,
      ⟨ep, Je, el, mQ, lQ, ϑ, tmL, by rw [qL]; exact cp, odL, inL⟩,
      ⟨ep, Je, el, mQ, lQ, ϑ, tmM, by rw [qM]; exact cp.pow_right _, odM, inM⟩⟩
  have dvL : IsSplitPlaceSetAwayFromEll l L D := ⟨dv.max, fun Q h => spl_mono fdK.1 fL.1 leL (dv.spl Q h), dv.ne, ⟨B₀, hB₀⟩,
    fun Q h g hg => dv.inv Q h g (Gal_anti (maximalReal_mono leL) hg)⟩
  have h2e : 2 * ((n - 1) / 2) = n - 1 := by
    obtain ⟨t, rfl⟩ := on
    omega
  obtain ⟨B, w0, rgB, aB, cB, lB, box, div, kn'⟩ := core1 (e := (n - 1) / 2) hInd hLo hG hShp har fil on n1
    dvL two (uC rg.conjSelfDual₂) aL (polarisedExponent_of_le fdK.1 fL.1 leL cmp.1 h2e) hE
    (fun φ => by rw [(uA _).1 fm.ap φ]; exact tile_ap oc hw)
    (fun Q h h' => (uP Q).2.1 (fm.sph Q h h' (by simp)))
    (fun Q h h' => spl_mono f1.1 fL.1 le2 (s1 Q (.inr ⟨h, h'⟩)).1)
    fun Q h => by
      obtain ⟨e, ϑ, a, b, c, d, i, -, -⟩ := tyD Q h
      exact ⟨e, ϑ, a, b, c, d, i⟩
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  have tL' : LocalLiftingRing.At l L P := ⟨inferInstance, hP, hlP⟩
  have tK : LocalLiftingRing.At l K P := ⟨inferInstance, hP, hlP⟩
  have rL : IsRep (loc L P) r := att.1.mono (loc_le.trans (Gal_anti leL))
  have rKP : IsRep (loc K P) r := att.1.mono loc_le
  have rW : IsRep (loc L P) (W true) := fil.rep.mono loc_le
  obtain ⟨-, cW, dW⟩ := fil.ell P hP hlP
  have sim := hSim l n _ L P r (W true) tL' rL rW
  obtain ⟨cT', M', dM, bM⟩ := box P hP hlP
  have crL : PadicHodge.D.cris n l L P r := (sim.2.2.1 cT').1 oc.pos cW
  obtain ⟨h, dh⟩ := Lw.ex n l L P r tL' rL crL
  have lKL : loc K P ≤ loc L P := (loc_eq leL (sK P (.inr ⟨hP, hlP⟩))).symm.le
  have res := Lw.res n l L K P r r tL' tK lKL rL rKP (.refl _ _)
  have rT : IsRep (loc L P) (tn r (W true)) := aB.1.mono loc_le
  have dT := sim.2.1 h _ dh dW
  have un := (Lw.uniq _ l L P _ M' _ tL' rT dM).1 dT
  refine ⟨⟨res.1 crL, h, -(w ⟨0, oc.pos⟩), res.2 h dh, fun j hj x hx => ?_⟩, fun hi i0 ir bg => ?_⟩
  · have b1 := bM j hj (x + w ⟨0, oc.pos⟩) (by
      rw [un j hj]
      exact Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map.2 ⟨_, Multiset.mem_map_of_mem w (Finset.mem_univ_val _), rfl⟩⟩)
    have b2 : ((n * (m ^ a * k) - 1 : ℕ) : ℤ) ≤ (n * (m ^ a * k) : ℕ) := by exact_mod_cast Nat.sub_le _ _
    exact ⟨by linarith [b1.1], by linarith [b1.2]⟩
  · obtain ⟨e₀, ϑ, -, -, -, -, -, tg1, tg2⟩ := tyD P₀ h0
    have d2 : LinearlyDisjointFromGalois K L X := disj_trans dj1 (disj_mono dj2 le_sup_left)
    have d3 : LinearlyDisjointFromGalois K Mt X := disj_trans dj1 (disj_mono dj3 le_sup_left)
    obtain ⟨imE, im1, -⟩ := up X L le_rfl leL d2
    obtain ⟨-, -, irM⟩ := up X Mt le_rfl (leL.trans (harrisFields_base_le_top har)) d3
    have big := ((hAdq l n _ L M Mt L₂ σ ι e' w D (θ true) (W true) (χ true) r P₀ e₀ hn
      (by rintro rfl; exact absurd on (by decide)) (fun h z hz => leL (hi h z hz)) inferInstance
      (att.1.mono (Gal_anti leL)) tg1 (im1 i0)).2 har fil imw dvL h0 tg2 (fun h => imE ▸ bg h)).1 (irM ir)
    obtain ⟨Q₀, hQ₀, g, hg, ns⟩ := rich
    have hgQ := dv.inv Q₀ hQ₀ g (Gal_anti (maximalReal_mono le1) hg)
    obtain ⟨-, dE⟩ := (hL1 l _ L ι B (tn r (W true)) D Q₀ (kn' big.1) hQ₀
      (two_same_of_not_same_smul two dv.max hQ₀ hgQ ns) big).1 div P hP hlP
    have un2 := (Lw.uniq _ l L P _ _ _ tL' rT dE).1 dT
    have nz : Finset.univ.val.map w ≠ 0 := fun z => by
      have c1 : Multiset.card (Finset.univ.val.map w) = m ^ a * k := by
        rw [Multiset.card_map]; exact Finset.card_fin _
      rw [z] at c1
      exact oc.pos.ne' (c1.symm.trans Multiset.card_zero)
    exact res.2 _ ((Lw.uniq n l L P r h _ tL' rL dh).2 fun j hj => PolarisedDeformation.K.monomialIrreducibility_statement.1 _ _ _ nz (by
      rw [← un2 j hj]; exact (ht_tile on oc hw hE j).symm))

end mh1
end PolarisedDeformation
