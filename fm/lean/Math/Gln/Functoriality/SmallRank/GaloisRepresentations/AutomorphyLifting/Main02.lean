import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.ChangeOfTypes
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.CMCompositum
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.HeckeOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
lemma LinearlyDisjointFromGalois.trans {F F₁ F' N : Fld} (h : LinearlyDisjointFromGalois F F₁ N) (h' : LinearlyDisjointFromGalois F₁ F' N) : LinearlyDisjointFromGalois F F' N :=
  fun g hg => by
    obtain ⟨a, ha, hb⟩ := h g hg
    obtain ⟨c, hc, hd⟩ := h' a ha
    exact ⟨c, hc, by simpa [mul_assoc] using mul_mem hd hb⟩
lemma LinearlyDisjointFromGalois.seed {F F' K E₀ M : Fld} (h : LinearlyDisjointFromGalois (F ⊔ E₀) (K ⊔ F ⊔ E₀) M)
    (h' : LinearlyDisjointFromGalois F F' (K ⊔ F ⊔ E₀ ⊔ M)) : LinearlyDisjointFromGalois (F ⊔ E₀) (K ⊔ F' ⊔ E₀) M := fun g hg => by
  obtain ⟨a, ha, hb⟩ := h g hg
  obtain ⟨c, hc, hd⟩ := h' a (Gal_sup_le_right (Gal_sup_le_left ha))
  have : c ∈ Gal (K ⊔ F ⊔ E₀) := by simpa using mul_mem ha (inv_mem (Gal_sup_le_left hd))
  exact ⟨c, mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨Gal_sup_le_left (Gal_sup_le_left this), hc⟩,
    Gal_sup_le_right this⟩, by simpa [mul_assoc] using mul_mem (Gal_sup_le_right hd) hb⟩

namespace World
variable {m : ℕ} {W : World m} {J : ℕ} {Q : ℕ → ℕ} {F F' K E₀ : Fld}

theorem step4 (H : W.Inputs J Q) (hm : m.Prime) (h2 : m ≠ 2) (hK : TR K) (hFK : F ≤ K) (hF : F ≤ F')
    {S : Finset ℕ} (b : Base m F' E₀ S) (π : Fin 2 → W.Cusp) (h : ∀ i, W.Mid F' E₀ S ∅ (π i))
    {X : Fld → Prop} (h93 : W.CongruentBaseChangeTransfer J Q X) (hX : X (K ⊔ F' ⊔ E₀))
    (hg : W.Good K F' E₀ (π 1)) : W.Good K F' E₀ (π 0) := by
  classical
  obtain ⟨Kt, fK, hKt, nK⟩ := @exists_normal K hK.1
  obtain ⟨fE, cm⟩ := isCMField_sup_of_totallyReal_imaginaryQuadratic b.tr b.imaginaryQuadratic₂
  have := nf (F' ⊔ E₀)
  obtain ⟨C⟩ := adConjExists ↥(F' ⊔ E₀)
  obtain ⟨nS, hnS⟩ := sig_fin b.tr.1 b.prime
  obtain ⟨B, hB⟩ := exists_places (F' ⊔ E₀) (upTo nS) fun p a => (mem_upTo.1 a).2
  obtain ⟨V, V0, V1, V2⟩ := lemma61 H.classCheb _ C B
  obtain ⟨n₁, k1, k2, k3, k4, k5, k6, k7⟩ : ∃ n, m + 1 ≤ n ∧
      (NumberField.discr ↥(F' ⊔ E₀)).natAbs ≤ n ∧ J ≤ n ∧ F.relfinrank Kt ≤ n ∧ 23 ^ m ^ 2 ≤ n ∧
      V.sup (fun w => (Ideal.absNorm w.asIdeal ^ m - 1) / (Ideal.absNorm w.asIdeal - 1)) ≤ n ∧
      V.sup (fun w => Ideal.absNorm w.asIdeal) ≤ n := by
    simp only [← max_le_iff]; exact ⟨_, le_rfl⟩
  obtain ⟨N₁, f₁, hN₁⟩ := H.hermite _ (upTo nS) m.factorial fE
  obtain ⟨t₁, q₁, w₁, θ₁, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, hπ⟩ :=
    step3 H hm h2 hK b ∅ (by simp) (by simp) π h f₁ n₁
  choose π' m' y' g' _ using hπ
  obtain ⟨N₂, f₂, hN₂⟩ := H.hermite _ (insert q₁ (upTo nS)) m.factorial fE
  obtain ⟨t₂, q₂, w₂, θ₂, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, hπ⟩ :=
    step3 H hm h2 hK b (∅ ∪ {w₁}) (by simpa using ⟨a6, a8, a9⟩) (by simp) π' m' f₂ (n₁ + t₁ + q₁)
  choose π'' m'' y'' g'' z'' using hπ
  have mm : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm.pos
  have c1 : t₁ < q₁ := by nlinarith
  have c2 : t₂ < q₂ := by nlinarith
  let D : Data := ⟨F', E₀, S, ![t₁, t₂], ![q₁, q₂], ![w₁, w₂], ![θ₁, θ₂]⟩
  have offS : ∀ {B : Finset ℕ} {P : Ideal Zb}, upTo nS ⊆ B → P.IsMaximal → Off B P → ¬ IsOverSetOrRamified F' S P :=
    fun x y z c => by obtain ⟨p, d, e⟩ := hnS _ y c; exact z p (x d) (mem_upTo.1 d).2 e
  have ok : D.Ok m := ⟨b, Fin.forall_fin_two.2 ⟨a1, b1⟩, Fin.forall_fin_two.2 ⟨a2, b2⟩,
    by simp [D]; omega, by simp [D]; omega, by simp [D, Fin.forall_fin_two]; omega,
    Fin.forall_fin_two.2 ⟨a6, b6⟩, Fin.forall_fin_two.2 ⟨a7, b7⟩, Fin.forall_fin_two.2 ⟨a8, b8⟩,
    Fin.forall_fin_two.2 ⟨a9, b9⟩, Fin.forall_fin_two.2 ⟨a11, b11⟩, Fin.forall_fin_two.2 ⟨a5, b5⟩,
    Fin.forall_fin_two.2 ⟨a12, b12⟩, Fin.forall_fin_two.2
      ⟨fun Ω x y z u => a10.trans (Gal_anti (hN₁ Ω x y z fun P c d =>
        u P c (offS le_rfl c d) (by simp))),
      fun Ω x y z u => b10.trans (Gal_anti (hN₂ Ω x y z fun P c d =>
        u P c (offS (Finset.subset_insert _ _) c d) fun _ e => d q₁ (by simp) a2 (e.nat a7)))⟩⟩
  have tn : ∀ i, n₁ < D.t i := Fin.forall_fin_two.2 ⟨a3, by simp [D]; omega⟩
  have qn : ∀ i, n₁ < D.q i := Fin.forall_fin_two.2 ⟨by simp [D]; omega, by simp [D]; omega⟩
  have inA : ∀ i, W.InSteinbergTypeClass D (π'' i) := fun i => ⟨(m'' i).1, (m'' i).2.1, (m'' i).2.2.1,
    Fin.forall_fin_two.2 ⟨z'' i w₁ (by simp) q₁ t₁ θ₁ a1 a11 a12 (y' i), y'' i⟩,
    fun P x y z => (m'' i).2.2.2 P x y (by simpa using ⟨z 0, z 1⟩)⟩
  have := cor64 H hm h93 D F K Kt ok ⟨hF, hFK, hKt, hK, fK, IsGaloisOverRat₂.over nK (hFK.trans hKt),
    fun i => ⟨by have := tn i; omega, Fin.forall_fin_two (p := fun i => Q (D.t i) < D.q i) |>.2
      ⟨a4, b4⟩ i⟩⟩ hX C V V0
    (fun v hv => ⟨(V1 v hv).1, fun P x y => ⟨fun c => by
      obtain ⟨p, d, e⟩ := hnS _ x c
      exact (V1 v hv).2.1 ((hB v).2 ⟨p, d, y ▸ (nat_mem_under _ P p).2 e⟩), fun i c => by
      have e1 := (nat_mem_under _ P _).1 (show ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ↥(F' ⊔ E₀)) ∈ _ by
        rw [y]; exact Ideal.absNorm_mem v.asIdeal)
      have e2 := (int_mem (ok.qp i) x (c.nat (ok.qw i)) (Ideal.absNorm v.asIdeal)).1 (by simpa using e1)
      have e3 := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)) (Int.natCast_dvd_natCast.1 e2)
      have := Finset.le_sup (f := fun w : Pl ↥(F' ⊔ E₀) => Ideal.absNorm w.asIdeal) hv
      have := qn i; omega⟩⟩) V2
    (fun i => ⟨by have := tn i; omega, fun c => by
      have := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero _)) (Int.natCast_dvd.1 c)
      have := tn i; simp only [D] at *; omega, fun w hw => by
      have := Finset.le_sup (f := fun w : Pl ↥(F' ⊔ E₀) =>
        (Ideal.absNorm w.asIdeal ^ m - 1) / (Ideal.absNorm w.asIdeal - 1)) hw
      have := tn i; simp only [D] at *; omega⟩) _ _ (inA 0) (inA 1) ((g'' 1).1 ((g' 1).1 hg))
  exact (g' 0).2 ((g'' 0).2 this)

theorem selfDualTotallyRealBaseChange_of_inputs (H : W.Inputs J Q) (hm : m.Prime) (h2 : m ≠ 2) (h93 : W.CongruentBaseChangeTransfer J Q NoOddPrimeRootOfUnity) :
    W.SelfDualTotallyRealBaseChange := by
  intro F K τ hFK hK hτ hirr
  have C := H.compat; have Lc := H.loc; have Pr := H.printed
  obtain ⟨E₀, hE, hZ⟩ := exists_Z H.cheb hK
  obtain ⟨π, hπ, hbc⟩ := exists_pi H hm h2 hτ hE
  refine descend H hm h2 hFK hK hτ hirr hπ hbc ?_
  have l0 : ∀ F : Fld, F ⊔ E₀ ≤ K ⊔ F ⊔ E₀ := fun _ => sup_le_sup_right le_sup_right _
  have f0 : ∀ F, TR F → FiniteDimensional ℚ ↥(K ⊔ F ⊔ E₀) := fun F h =>
    fd_sup (fd_sup hK.1 h.1) hE.fd
  obtain ⟨M, π₀, fM, -, dM, h₀, w₀, s₀⟩ := Pr.seed F E₀ _ hτ.1 hE (f0 F hτ.1) (l0 F)
  have fN := fd_sup (f0 F hτ.1) fM
  obtain ⟨nN, hnN⟩ := ram_bound fN
  obtain ⟨B₁, hB₁⟩ := C.unr_ae π hπ.pol
  obtain ⟨B₀, hB₀⟩ := C.unr_ae π₀ h₀.pol
  obtain ⟨p₀, p₁, z0, z1, z2, z3, z4, z5, z6⟩ := hZ (m ^ 2 + 2 + nN + B₁.sup id + B₀.sup id)
  have zz : ∀ p ∈ ({p₀, p₁} : Finset ℕ), p.Prime ∧ m ^ 2 + 2 + nN + B₁.sup id + B₀.sup id < p ∧
      Spl p (K ⊔ F ⊔ E₀) := by
    rw [sup_eq_left.2 hFK]; simpa using ⟨⟨z0, z2, z5⟩, z1, by omega, z6⟩
  obtain ⟨F₁, π₁, u, t, dj, h₁, w₁, um, us, g₁, Z₁⟩ := step1 H hm.pos hK hπ fN (p₀ := p₀) (p₁ := p₁)
    (fun p a => by
      obtain ⟨x, y, z⟩ := zz p a
      exact ⟨x, by omega, z, hnN p x (by omega), fun P b c =>
        hB₁ P b (off_of_lt b x c (by omega))⟩) (hirr.imp
    fun B hB l _ ι a N x y => (H.l12 F τ l ι N hτ (hB l ι a) x (le_sup_left.trans y)).iso
      ((Pr.baseChange_galoisRep F E₀ τ π hτ hπ hbc l ι).mono (Gal_anti y)))
  refine g₁ ?_
  have le1 := tower_le t
  have l1 : F ⊔ E₀ ≤ F₁ ⊔ E₀ := sup_le_sup_right le1 _
  have d1 := dM.seed dj
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota 2
  obtain ⟨π₀', h₀', e₀⟩ := (s₀ 2 ι).2 F₁ h₁.1 le1 fun g hg =>
    (d1 g hg).imp fun _ a => ⟨Gal_anti (l0 F₁) a.1, a.2⟩
  have e : ∀ (l : ℕ) [Fact l.Prime] ι, Iso (Gal (F₁ ⊔ E₀)) (gen (W.r π₀ l ι)) (gen (W.r π₀' l ι)) :=
    fun l _ ι' => h₀'.fld ▸ C.one_all π₀ π₀' h₀.pol h₀'.pol (by rw [h₀.fld, h₀'.fld]; exact l1) 2 ι
      (h₀'.fld ▸ e₀) l ι'
  obtain ⟨p, pp, pu⟩ := exists_prime_under u
  obtain ⟨F', S, le2, b, Z₂, hs⟩ := step2 H (by have := hm.two_le; omega) hK ![π₁, π₀']
    (Fin.forall_fin_two.2 ⟨h₁, h₀'⟩)
    (Fin.forall_fin_two.2 ⟨w₁, (C.w0 h₀' ι).2 fun P a c =>
      Lc.stable_eta 2 _ _ P _ _ l1 h₀'.fd (e₀.mono loc_le) ((C.w0 h₀ ι).1 w₀ P a c)⟩) fN
    (Fin.forall_fin_two.2 ⟨Z₁, fun p a => by
      obtain ⟨x, y, -⟩ := zz p a
      refine ⟨x, by omega, (Z₁ p a).2.2.1, (Z₁ p a).2.2.2.1, fun P b c => ?_⟩
      have n2 : ((2 : ℕ) : Zb) ∉ P := fun d => by
        have := prime_unique b.ne_top x Nat.prime_two c d; omega
      exact (C.unramified_iff_galoisRep_unramified h₀' ι b n2).2 (e₀.unram (((C.unramified_iff_galoisRep_unramified h₀ ι b n2).1
        (hB₀ P b (off_of_lt b x c (by omega)))).mono l1))⟩)
    ⟨{p}, Fin.forall_fin_two.2 ⟨fun l _ ι a F' x y _ => Lc.st_irr _ _ _ h₁ l ι u _ um
      (fun c => a (by simpa using prime_unique um.ne_top Fact.out pp c pu)) us (f0 F' x)
      ((sup_le_sup_right y _).trans (l0 F')), fun l _ ι _ F' x y z =>
      ((s₀ l ι).1 _ (f0 F' x) ((sup_le_sup_right (le1.trans y) _).trans (l0 F'))
        (dM.seed (dj.trans z))).iso
        ((e l ι).mono (Gal_anti ((sup_le_sup_right y _).trans (l0 F'))))⟩⟩
  choose π' m' g' using hs
  refine (g' 0).2 (step4 H hm h2 hK hFK (le1.trans le2) b π' m' h93
    (zCond_of_split_primes z0 z1 z3 z4 (Z₂ _ (by simp)) (Z₂ _ (by simp))) ((g' 1).1 ⟨2, inferInstance, ι, ?_⟩))
  exact ((s₀ 2 ι).2 (K ⊔ F₁) (hK.sup h₁.1) (le1.trans le_sup_right) d1).iso
    (e₀.symm.mono (Gal_anti (l0 F₁)))

end World
end AutomorphyLiftingStatement
end
section

namespace AutomorphyLiftingStatement

theorem section9 : BaseChangeOfInputs := fun _ _ _ _ hm h2 H => 
  ⟨fun T => ⟨World.prop93 H hm.pos T, World.selfDualTotallyRealBaseChange_of_inputs H hm h2 fun D F K Kt a b _ =>
    World.prop93 H hm.pos T D F K Kt a b trivial⟩, fun _ T =>
    ⟨World.prop93_odd H hm.two_le T, World.selfDualTotallyRealBaseChange_of_inputs H hm h2 (World.prop93_odd H hm.two_le T)⟩⟩

theorem main : (ClassCheb → ExistsSplitUniformiserPlaces) ∧ NoOrder ∧ HeckeCosetCountCongruence ∧ AdConjExists ∧ TameExists ∧ BaseChangeOfInputs :=
  ⟨lemma61, noOrder, heckeCosetCountCongruence_holds, adConjExists, tameExists, section9⟩

end AutomorphyLiftingStatement

end
