import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.TameCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2
section
variable {l m : ℕ} [Fact l.Prime] {A : Type} [Group A]

structure BigImageCase (ρ : A →* GL (Fin m) (kl l)) (T : Subgroup A) (s q : ℕ) (x φ : A) : Prop where
  big : TameTaylorWilesSystems.IsBigSimpleModCentre (Set.range ρ)
  cyc : TameTaylorWilesSystems.Cyc s q (ρ x)
  rel : ρ (φ * x * φ⁻¹) = ρ x ^ q
  ns : ∃ h ∈ T, ρ h ∉ Subgroup.center _
def MonomialImageCase (ρ : A →* GL (Fin m) (kl l)) (T : Subgroup A) (g₀ : A) : Prop :=
  (∀ a ∈ T, ∀ b ∈ T, ρ a * ρ b = ρ b * ρ a) ∧ ∃ c : kl l, (ρ g₀).val.charpoly = X ^ m - C c

lemma monomialImageCase_commutator_eq_one {ρ : A →* GL (Fin m) (kl l)} {T : Subgroup A} {g₀ : A} (h : MonomialImageCase ρ T g₀) {n : A}
    (hn : n ∈ ⁅T, T⁆) : ρ n = 1 := by
  have : ⁅T, T⁆ ≤ ρ.ker := Subgroup.commutator_le.2 fun a ha b hb => by
    rw [MonoidHom.mem_ker, commutatorElement_def]
    simp only [map_mul, map_inv]
    rw [h.1 a ha b hb]
    group
  exact this hn

variable {D : Type} [Group D]
lemma lift_der (f : A →* D) (T : Subgroup A) (hf : Function.Surjective f) {n : T.map f}
    (hn : n ∈ derivedSeries (T.map f) 1) : ∃ n' ∈ ⁅T, T⁆, f n' = n := by
  have h1 : (n : D) ∈ (derivedSeries (T.map f) 1).map (T.map f).subtype := ⟨n, hn, rfl⟩
  have h2 : (derivedSeries (T.map f) 1).map (T.map f).subtype = ⁅T.map f, T.map f⁆ := by
    have e : (⊤ : Subgroup (T.map f)).map (T.map f).subtype = T.map f := by
      rw [← MonoidHom.range_eq_map]; exact Subgroup.range_subtype _
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.map_commutator, e]
  rw [h2, ← Subgroup.map_commutator] at h1
  obtain ⟨n', a, b⟩ := h1
  exact ⟨n', a, b⟩

lemma core {ρ : Fin 2 → A →* GL (Fin m) (kl l)} {T : Subgroup A} {s q : ℕ} {x φ g₀ : A} (m3 : 3 ≤ m)
    (mo : Odd m) (sp : s.Prime) (ho : orderOf (q : ZMod s) = m) (hT : T.Normal)
    (fin : ∀ i, Finite (ρ i).range) (H : ∀ i, BigImageCase (ρ i) T s q x φ ∨ MonomialImageCase (ρ i) T g₀) :
    ∃ n ∈ ⁅T, T⁆, ∀ i, ∃ a : kl l, (ρ i (g₀ * n)).val.charpoly = X ^ m - C a := by
  let F : A →* GL (Fin m) (kl l) × GL (Fin m) (kl l) := (ρ 0).prod (ρ 1)
  let f := F.rangeRestrict
  have hf : Function.Surjective f := F.rangeRestrict_surjective
  let pr : Fin 2 → (GL (Fin m) (kl l) × GL (Fin m) (kl l)) →* GL (Fin m) (kl l) :=
    ![MonoidHom.fst _ _, MonoidHom.snd _ _]
  let r : Fin 2 → F.range →* GL (Fin m) (kl l) := fun i => (pr i).comp F.range.subtype
  have rf : ∀ i a, r i (f a) = ρ i a := by
    intro i a
    fin_cases i <;> rfl
  have : Finite F.range := by
    have h0 : (Set.range (ρ 0)).Finite := by have := fin 0; exact Set.toFinite (((ρ 0).range : Subgroup _) : Set (GL (Fin m) (kl l)))
    have h1 : (Set.range (ρ 1)).Finite := by have := fin 1; exact Set.toFinite (((ρ 1).range : Subgroup _) : Set (GL (Fin m) (kl l)))
    exact Set.Finite.to_subtype ((h0.prod h1).subset (by
      rintro _ ⟨a, rfl⟩; exact ⟨⟨a, rfl⟩, ⟨a, rfl⟩⟩))
  have rng : ∀ i, Set.range (r i) = Set.range (ρ i) := fun i => by
    ext y
    constructor
    · rintro ⟨d, rfl⟩
      obtain ⟨a, rfl⟩ := hf d
      exact ⟨a, (rf i a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨f a, rf i a⟩
  have hM : (T.map f).Normal := hT.map f hf
  have nsM : ∀ i, BigImageCase (ρ i) T s q x φ → ∃ h ∈ T.map f, r i h ∉ Subgroup.center _ := fun i b => by
    obtain ⟨h, hh, c⟩ := b.ns
    exact ⟨f h, ⟨h, hh, rfl⟩, by rwa [rf]⟩
  have relM : ∀ i, BigImageCase (ρ i) T s q x φ → r i (f φ * f x * (f φ)⁻¹) = r i (f x) ^ q := fun i b => by
    rw [← map_inv, ← map_mul, ← map_mul, rf, rf]; exact b.rel
  have one : ∀ i, BigImageCase (ρ i) T s q x φ → ∃ n ∈ ⁅T, T⁆, ∃ a : kl l,
      (ρ i (g₀ * n)).val.charpoly = X ^ m - C a := fun i b => by
    obtain ⟨n, hn, -, a, ha⟩ := TameTaylorWilesSystems.adAll.2.2.2.2.1 m l s q F.range (r i) (T.map f) (f x) (f φ) (f g₀)
      m3 mo sp ho (rng i ▸ b.big) (by rw [rf]; exact b.cyc) (relM i b) hM (nsM i b)
    obtain ⟨n', h1, h2⟩ := lift_der f T hf (hn 1)
    exact ⟨n', h1, a, by rw [← rf, map_mul, h2]; exact ha⟩
  rcases H 0 with b0 | m0 <;> rcases H 1 with b1 | m1
  · obtain ⟨n, hn, hh⟩ := TameTaylorWilesSystems.adAll.2.2.2.2.2.1 m l s q F.range r (T.map f) (f x) (f φ) (f g₀) m3 mo sp ho hM
      (fun i => by
        have b : BigImageCase (ρ i) T s q x φ := by fin_cases i; exacts [b0, b1]
        exact ⟨rng i ▸ b.big, by rw [rf]; exact b.cyc, relM i b, nsM i b⟩)
    obtain ⟨n', h1, h2⟩ := lift_der f T hf (hn 1)
    exact ⟨n', h1, fun i => by
      obtain ⟨a, ha⟩ := hh i
      exact ⟨a, by rw [← rf, map_mul, h2]; exact ha⟩⟩
  · obtain ⟨n, hn, a, ha⟩ := one 0 b0
    refine ⟨n, hn, fun i => ?_⟩
    fin_cases i
    · exact ⟨a, ha⟩
    · obtain ⟨c, hc⟩ := m1.2
      exact ⟨c, by simp only [Fin.mk_one, Fin.isValue, map_mul, monomialImageCase_commutator_eq_one m1 hn, mul_one]; exact hc⟩
  · obtain ⟨n, hn, a, ha⟩ := one 1 b1
    refine ⟨n, hn, fun i => ?_⟩
    fin_cases i
    · obtain ⟨c, hc⟩ := m0.2
      exact ⟨c, by simp only [Fin.zero_eta, Fin.isValue, map_mul, monomialImageCase_commutator_eq_one m0 hn, mul_one]; exact hc⟩
    · exact ⟨a, ha⟩
  · refine ⟨1, one_mem _, fun i => ?_⟩
    rw [mul_one]
    fin_cases i
    exacts [m0.2, m1.2]

end
end ha2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {l : ℕ} [Fact l.Prime] {m m' : ℕ} {K : Fld} {P : Ideal Zb}

lemma irr_big {r : Rep m (kl l)} {H₀ : Subgroup G} (m3 : 3 ≤ m) (mo : Odd m)
    (big : TameTaylorWilesSystems.IsBigSimpleModCentre (r '' (H₀ : Set G))) : Irr H₀ r :=
  (TameTaylorWilesSystems.adAll.2.1 m l _).2.1 H₀ r rfl (((TameTaylorWilesSystems.adAll.2.1 m l _).1 big).2 m3 mo)

lemma as_of_mono (fd : FiniteDimensional ℚ K) {r : Rep m (Ol l)} (hr : IsRep (Gal K) r) (ml : m < l)
    (hm : 0 < m) {Y : GL (Fin m) (kl l)} (hY : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red r g * Y⁻¹) τ)
    (irr : Irr (Gal K ⊓ Gal (cyc l)) (red r)) :
    TameTaylorWilesSystems.IsAdequateSpanning (red r '' ((Gal K ⊓ Gal (cyc l) : Subgroup G) : Set G)) := by
  obtain ⟨U₁, -, nd1, mem1⟩ := finite_prime_to_ell_image_of_monomial fd hr ml hY
  let H₀ : Subgroup G := Gal K ⊓ Gal (cyc l)
  let f : H₀ →* GL (Fin m) (kl l) :=
    MonoidHom.mk' (fun g => red r g) fun a b => hr.1.red _ (Subgroup.mem_inf.1 a.2).1 _
      (Subgroup.mem_inf.1 b.2).1
  refine TameTaylorWilesSystems.adAll.2.2.1 m l H₀ (red r) f.range hm (hr.1.red.mono inf_le_left) irr
    (by ext y; simp [f]) fun hd => nd1 (hd.trans (Subgroup.card_dvd_of_le ?_))
  rintro _ ⟨g, rfl⟩
  exact mem1 g (Subgroup.mem_inf.1 g.2).1

lemma tens_ad {r : Rep m (Ol l)} {r' : Rep m' (Ol l)} {H₀ : Subgroup G} (m3 : 3 ≤ m) (mo : Odd m)
    (hrH : IsHom H₀ (red r)) (hr'H : IsHom H₀ (red r')) (big : TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (H₀ : Set G)))
    (as' : TameTaylorWilesSystems.IsAdequateSpanning (red r' '' (H₀ : Set G))) {y : G} (hy : y ∈ H₀) (hy1 : red r' y = 1)
    (hy2 : red r y ∉ Subgroup.center _) : Irr H₀ (red (tn r r')) := by
  let Kn : Subgroup G :=
    { carrier := {g | g ∈ H₀ ∧ red r' g = 1}
      mul_mem' := fun {a b} ha hb => ⟨H₀.mul_mem ha.1 hb.1, by rw [hr'H _ ha.1 _ hb.1, ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨H₀.one_mem, hr'H.one⟩
      inv_mem' := fun {a} ha => ⟨H₀.inv_mem ha.1, by rw [hr'H.inv ha.1, ha.2, inv_one]⟩ }
  have := (TameTaylorWilesSystems.adAll.1 m m' l H₀ Kn (red r) (red r') m3 mo hrH hr'H big as' (fun g hg => hg.1)
    (fun g hg h hh => ⟨H₀.mul_mem (H₀.mul_mem hg hh.1) (H₀.inv_mem hg), by
      rw [hr'H _ (H₀.mul_mem hg hh.1) _ (H₀.inv_mem hg), hr'H _ hg _ hh.1, hh.2, mul_one,
        hr'H.inv hg, mul_inv_cancel]⟩)
    ⟨y, ⟨hy, hy1⟩, hy2⟩ ⟨⊥, inferInstance, fun h hh => by rw [hh.2]; exact one_mem _⟩).2
  have e : red (tn r r') = TameTaylorWilesSystems.kroneckerRep₃ (red r) (red r') := funext fun g => red_tensor_eq_kroneckerGLUnequalRank r r' g
  rw [e]; exact this

lemma mono_g {r : Rep m (Ol l)} (hr : IsHom (Gal K) r) {Y : GL (Fin m) (kl l)} {σ} {φ h : G}
    (hφ : φ ∈ Gal K) (hK : h ∈ Gal K) (hσ : LarsenPink.Mono (Y * red r φ * Y⁻¹) σ)
    (h1 : LarsenPink.Mono (Y * red r h⁻¹ * Y⁻¹) 1) : LarsenPink.Mono (Y * red r (h⁻¹ * φ) * Y⁻¹) σ := by
  have e : Y * red r (h⁻¹ * φ) * Y⁻¹ = (Y * red r h⁻¹ * Y⁻¹) * (Y * red r φ * Y⁻¹) := by
    rw [hr.red _ (inv_mem hK) _ hφ]; group
  rw [e]; simpa using LarsenPink.gal_mono_mul h1 hσ

lemma residual_irreducible_of_monomial_inertia (hC : CycTot) (fd : FiniteDimensional ℚ K) {ι : Ql l ≃+* ℂ} {r : Rep m (Ol l)}
    (hr : IsRep (Gal K) r) {t : ℕ} (tp : t.Prime) (tl : l ≠ t) (mt : m < t) (hm : 1 ≤ m)
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {ϑ : G → ℂˣ} (T : Tm K P t ϑ)
    (tc : t.Coprime (GaloisComparison.qq K P)) (hto : orderOf (GaloisComparison.qq K P : ZMod t) = m)
    (tI : InT ι K P r (charPowerOrbit m (GaloisComparison.qq K P) ϑ)) {x : G} (hx : x ∈ Ine P ⊓ Gal K)
    (hxo : orderOf (ϑ x) = t) {φ : G} (hφ : IsFrob K P φ) (hun : UnramIn l K)
    {Y : GL (Fin m) (kl l)} (hY : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red r g * Y⁻¹) τ)
    (hIl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q, LarsenPink.Mono (Y * red r g * Y⁻¹) 1) :
    Irr (Gal K ⊓ Gal (cyc l)) (red r) := by
  obtain ⟨d, σ, hd, hprim, hσ, hrel⟩ := mdata fd hr.1 tp tl mt hm hP T tc hto tI hx hxo hφ hY
  obtain ⟨tr, inj⟩ := orbit hσ (rel_mat hd hrel) hprim hto tp.ne_zero
  obtain ⟨Q, h, hQ, hlQ, hh, hK, hg⟩ := exists_inertia_inv_mul_mem_gal_cyc hC hun hφ.1
  refine irr_conj Y (irr_of_diag_mono (ρ := fun g => Y * red r g * Y⁻¹) (x := x) (g := h⁻¹ * φ)
    (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).2, x_cyc hP hl (Subgroup.mem_inf.1 hx).1⟩) hg inj hd
    (mono_g hr.1 hφ.1 hK hσ (hIl Q hQ hlQ _ (inv_mem hh))) tr)

lemma irr_mono2 (hC : CycTot) (fd : FiniteDimensional ℚ K) {ι : Ql l ≃+* ℂ} {r : Rep m (Ol l)}
    {r' : Rep m' (Ol l)} (hr : IsRep (Gal K) r) (hr' : IsRep (Gal K) r') {t t' : ℕ} (tp : t.Prime)
    (tp' : t'.Prime) (tt : t ≠ t') (tl : l ≠ t) (tl' : l ≠ t') (mt : m < t) (mt' : m' < t')
    (hm : 1 ≤ m) (hm' : 1 ≤ m') (cm : m.Coprime m') (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    {ϑ ϑ' : G → ℂˣ} (T : Tm K P t ϑ) (T' : Tm K P t' ϑ')
    (tc : t.Coprime (GaloisComparison.qq K P)) (tc' : t'.Coprime (GaloisComparison.qq K P))
    (hto : orderOf (GaloisComparison.qq K P : ZMod t) = m) (hto' : orderOf (GaloisComparison.qq K P : ZMod t') = m')
    (tI : InT ι K P r (charPowerOrbit m (GaloisComparison.qq K P) ϑ)) (tI' : InT ι K P r' (charPowerOrbit m' (GaloisComparison.qq K P) ϑ'))
    {x : G} (hx : x ∈ Ine P ⊓ Gal K) (hxo : orderOf (ϑ x) = t) (hxo' : orderOf (ϑ' x) = t')
    {φ : G} (hφ : IsFrob K P φ) (hun : UnramIn l K)
    {Y : GL (Fin m) (kl l)} (hY : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red r g * Y⁻¹) τ)
    (hIl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q, LarsenPink.Mono (Y * red r g * Y⁻¹) 1)
    {Y' : GL (Fin m') (kl l)} (hY' : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y' * red r' g * Y'⁻¹) τ)
    (hIl' : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q,
      LarsenPink.Mono (Y' * red r' g * Y'⁻¹) 1) :
    Irr (Gal K ⊓ Gal (cyc l)) (red (tn r r')) := by
  obtain ⟨d, σ, hd, hprim, hσ, hrel⟩ := mdata fd hr.1 tp tl mt hm hP T tc hto tI hx hxo hφ hY
  obtain ⟨d', σ', hd', hprim', hσ', hrel'⟩ :=
    mdata fd hr'.1 tp' tl' mt' hm' hP T' tc' hto' tI' hx hxo' hφ hY'
  set q := GaloisComparison.qq K P
  have cv : ∀ g, TameTaylorWilesSystems.kroneckerGLUnequalRank Y Y' * red (tn r r') g * (TameTaylorWilesSystems.kroneckerGLUnequalRank Y Y')⁻¹ =
      TameTaylorWilesSystems.kroneckerGLUnequalRank (Y * red r g * Y⁻¹) (Y' * red r' g * Y'⁻¹) := fun g => by rw [red_tensor_eq_kroneckerGLUnequalRank, kroneckerGLUnequalRank_conj]
  have hdt := kroneckerGLUnequalRank_diagonal hd hd'
  have rel : TameTaylorWilesSystems.kroneckerGLUnequalRank (Y * red r φ * Y⁻¹) (Y' * red r' φ * Y'⁻¹) *
      TameTaylorWilesSystems.kroneckerGLUnequalRank (Y * red r x * Y⁻¹) (Y' * red r' x * Y'⁻¹) =
      TameTaylorWilesSystems.kroneckerGLUnequalRank (Y * red r x * Y⁻¹) (Y' * red r' x * Y'⁻¹) ^ q *
        TameTaylorWilesSystems.kroneckerGLUnequalRank (Y * red r φ * Y⁻¹) (Y' * red r' φ * Y'⁻¹) := by
    rw [← kroneckerGLUnequalRank_mul, hrel, hrel', ← kroneckerGLUnequalRank_pow, kroneckerGLUnequalRank_mul]
  have cop : t.Coprime t' := (Nat.coprime_primes tp tp').2 tt
  obtain ⟨tr, inj⟩ := orbit (monomial_kroneckerGLUnequalRank hσ hσ') (rel_mat hdt rel)
    (fun i => prim_mul (hprim _) (hprim' _) cop) (ord_mul cop hto hto' cm)
    (Nat.mul_ne_zero tp.ne_zero tp'.ne_zero)
  obtain ⟨Q, h, hQ, hlQ, hh, hK, hg⟩ := exists_inertia_inv_mul_mem_gal_cyc hC hun hφ.1
  refine irr_conj (TameTaylorWilesSystems.kroneckerGLUnequalRank Y Y') (irr_of_diag_mono (x := x) (g := h⁻¹ * φ)
    (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).2, x_cyc hP hl (Subgroup.mem_inf.1 hx).1⟩) hg inj
    (by rw [cv]; exact hdt) (σ := ps σ σ') ?_ tr)
  rw [cv]
  exact monomial_kroneckerGLUnequalRank (mono_g hr.1 hφ.1 hK hσ (hIl Q hQ hlQ _ (inv_mem hh)))
    (mono_g hr'.1 hφ.1 hK hσ' (hIl' Q hQ hlQ _ (inv_mem hh)))

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {K : Fld} {P : Ideal Zb}

lemma lt_of_primeOrderBound_lt {n e : ℕ} (h : PrimeOrderBound n < e) : n < e := by
  have h1 : n ^ 2 < 23 ^ n ^ 2 := Nat.lt_pow_self (by norm_num)
  have h2 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  have h3 : 23 ^ n ^ 2 ≤ PrimeOrderBound n := le_max_right _ _
  omega

lemma residual_inertia_not_mem_center {ι : Ql l ≃+* ℂ} {r : Rep m (Ol l)} {t : ℕ} {ϑ : G → ℂˣ}
    (tI : InT ι K P r (charPowerOrbit m (GaloisComparison.qq K P) ϑ)) (m2 : 2 ≤ m) (tp : t.Prime) (tl : l ≠ t)
    (hto : orderOf (GaloisComparison.qq K P : ZMod t) = m) {y : G} (hy : y ∈ Ine P ⊓ Gal K)
    (hyo : orderOf (ϑ y) = t) : red r y ∉ Subgroup.center _ := by
  have h1 : ϑ y ^ t = 1 := by rw [← hyo]; exact pow_orderOf_eq_one _
  have h2 : ϑ y ≠ 1 := fun h => tp.one_lt.ne' (by rw [← hyo, h, orderOf_one])
  obtain ⟨X, ζ, hζ, hX⟩ := red_conj_diagonal_of_inertial_type tI (by omega) tp tl hto hy h1 h2
  refine not_center hX (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) fun e => ?_
  have := LarsenPink.gal_pow_inj hζ hto (i := 0) (j := 1) (by omega) (by omega) e tp.ne_zero
  omega

lemma triv_pow {ι : Ql l ≃+* ℂ} {r : Rep m (Ol l)} {ϑ : G → ℂˣ}
    (tI : InT ι K P r (charPowerOrbit m (GaloisComparison.qq K P) ϑ)) (hϑ : IsHom (Ine P ⊓ Gal K) ϑ) {y : G}
    (hy : y ∈ Ine P ⊓ Gal K) (h1 : ϑ y = 1) : red r y = 1 := by
  have := red_eq_pow_of_inertial_type tI hy (one_mem _) (k := 0) (by rw [h1, pow_zero])
  rwa [pow_zero] at this
end ha

theorem H.irrT (hC : ha.CycTot) : H.IrreducibleOverCyclotomic := by
  intro l m _ K ι r P t hm m2 fd hr hTy hIm
  obtain ⟨tp, tJ, tl, hP, hl, ϑ, T, tc, hto, tI⟩ := hTy
  have m3 : 3 ≤ m := by have := hm.two_le; omega
  have mo : Odd m := hm.odd_of_ne_two m2
  have mt : m < t := ha.lt_of_primeOrderBound_lt tJ
  have tl' : l ≠ t := tl.symm
  haveI := fd; haveI := nf K; haveI := hP
  obtain ⟨φ, hφ⟩ := exists_frob K P
  obtain ⟨g0, hg0, hg0o⟩ := T.2.2.2
  have irr1 : Irr (Gal K ⊓ Gal (cyc l)) (red r) := by
    rcases hIm with big | ⟨ml, hun, Y, hY, hIl⟩
    · exact ha.irr_big m3 mo big
    · exact ha.residual_irreducible_of_monomial_inertia hC fd hr tp tl' mt (by omega) hP hl T tc hto tI hg0 hg0o hφ hun hY hIl
  refine ⟨?_, irr1, ?_⟩
  · rcases hIm with big | ⟨ml, hun, Y, hY, hIl⟩
    · exact Or.inl big
    · exact Or.inr (ha.finite_prime_to_ell_image_of_monomial fd hr ml hY)
  intro m' t' r' hm' m2' mm' hr' hTy' hIm'
  obtain ⟨tp', tJ', tl2, -, -, ϑ', T', tc', hto', tI'⟩ := hTy'
  have m3' : 3 ≤ m' := by have := hm'.two_le; omega
  have mo' : Odd m' := hm'.odd_of_ne_two m2'
  have mt' : m' < t' := ha.lt_of_primeOrderBound_lt tJ'
  have tl2' : l ≠ t' := tl2.symm
  have tt : t ≠ t' := fun e => mm' (hto.symm.trans (by rw [e]; exact hto'))
  have cop : t.Coprime t' := (Nat.coprime_primes tp tp').2 tt
  have cm : m.Coprime m' := (Nat.coprime_primes hm hm').2 mm'
  obtain ⟨g1, hg1, hg1o⟩ := T'.2.2.2
  have irr1' : Irr (Gal K ⊓ Gal (cyc l)) (red r') := by
    rcases hIm' with big | ⟨ml, hun, Y, hY, hIl⟩
    · exact ha.irr_big m3' mo' big
    · exact ha.residual_irreducible_of_monomial_inertia hC fd hr' tp' tl2' mt' (by omega) hP hl T' tc' hto' tI' hg1 hg1o hφ hun hY hIl
  have a0 : g0 ^ t' ∈ (Ine P ⊓ Gal K : Subgroup G) := Subgroup.pow_mem _ hg0 _
  have a1 : g1 ^ t ∈ (Ine P ⊓ Gal K : Subgroup G) := Subgroup.pow_mem _ hg1 _
  have hx : g0 ^ t' * g1 ^ t ∈ (Ine P ⊓ Gal K : Subgroup G) := Subgroup.mul_mem _ a0 a1
  have hxo : orderOf (ϑ (g0 ^ t' * g1 ^ t)) = t := by
    rw [T.1 _ a0 _ a1, T.1.pow hg0, T.1.pow hg1, T.2.2.1 g1 hg1, mul_one,
      Nat.Coprime.orderOf_pow (by rw [hg0o]; exact cop), hg0o]
  have hxo' : orderOf (ϑ' (g0 ^ t' * g1 ^ t)) = t' := by
    rw [T'.1 _ a0 _ a1, T'.1.pow hg0, T'.1.pow hg1, T'.2.2.1 g0 hg0, one_mul,
      Nat.Coprime.orderOf_pow (by rw [hg1o]; exact cop.symm), hg1o]
  set x := g0 ^ t' * g1 ^ t
  have hxH : ∀ n : ℕ, x ^ n ∈ (Gal K ⊓ Gal (cyc l) : Subgroup G) := fun n =>
    Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 (Subgroup.pow_mem _ hx n)).2,
      ha.x_cyc hP hl (Subgroup.mem_inf.1 (Subgroup.pow_mem _ hx n)).1⟩
  rcases hIm with big | ⟨ml, hun, Y, hY, hIl⟩
  · have as' : TameTaylorWilesSystems.IsAdequateSpanning (red r' '' ((Gal K ⊓ Gal (cyc l) : Subgroup G) : Set G)) := by
      rcases hIm' with big' | ⟨ml', hun', Y', hY', hIl'⟩
      · exact ((TameTaylorWilesSystems.adAll.2.1 m' l _).1 big').2 m3' mo'
      · exact ha.as_of_mono fd hr' ml' hm'.pos hY' irr1'
    refine ha.tens_ad m3 mo (hr.1.red.mono inf_le_left) (hr'.1.red.mono inf_le_left) big as'
      (hxH t') (ha.triv_pow tI' T'.1 (Subgroup.pow_mem _ hx _) ?_)
      (ha.residual_inertia_not_mem_center tI (by omega) tp tl' hto (Subgroup.pow_mem _ hx _) ?_)
    · rw [T'.1.pow hx, ← hxo', pow_orderOf_eq_one]
    · rw [T.1.pow hx, Nat.Coprime.orderOf_pow (by rw [hxo]; exact cop), hxo]
  · rcases hIm' with big' | ⟨ml', hun', Y', hY', hIl'⟩
    · have as : TameTaylorWilesSystems.IsAdequateSpanning (red r '' ((Gal K ⊓ Gal (cyc l) : Subgroup G) : Set G)) :=
        ha.as_of_mono fd hr ml hm.pos hY irr1
      have := ha.tens_ad m3' mo' (hr'.1.red.mono inf_le_left) (hr.1.red.mono inf_le_left) big' as
        (hxH t) (ha.triv_pow tI T.1 (Subgroup.pow_mem _ hx _) (by rw [T.1.pow hx, ← hxo, pow_orderOf_eq_one]))
        (ha.residual_inertia_not_mem_center tI' (by omega) tp' tl2' hto' (Subgroup.pow_mem _ hx _)
          (by rw [T'.1.pow hx, Nat.Coprime.orderOf_pow (by rw [hxo']; exact cop.symm), hxo']))
      have e1 : red (tn r r') = fun g => TameTaylorWilesSystems.kroneckerGLUnequalRank (red r g) (red r' g) := funext (ha.red_tensor_eq_kroneckerGLUnequalRank r r')
      have e2 : red (tn r' r) = fun g => TameTaylorWilesSystems.kroneckerGLUnequalRank (red r' g) (red r g) := funext (ha.red_tensor_eq_kroneckerGLUnequalRank r' r)
      rw [e1]; rw [e2] at this; exact ha.irr_swap this
    · exact ha.irr_mono2 hC fd hr hr' tp tp' tt tl' tl2' mt mt' (by omega) (by omega) cm hP hl T T'
        tc tc' hto hto' tI tI' hx hxo hxo' hφ hun hY hIl hY' hIl'

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Fld} {P : Ideal Zb}

abbrev te (p : ℕ) [Fact p.Prime] (c : ℤ) : G → (Ol p)ˣ := fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g ^ c

lemma coe_cyclotomicPower (c : ℤ) (g : G) : ((te p c g : Ol p) : Ql p) = eps p g ^ c := by
  have h : WeilDeligneTheory.A.uq p (te p c g) = WeilDeligneTheory.A.uq p (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g) ^ c := map_zpow _ _ _
  rw [← WeilDeligneTheory.A.coe_integralUnit_inclusion, h, Units.val_zpow_eq_zpow_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]

theorem tw_of (c : ℤ) (σ : Rep n (Ol p)) :
    (PadicHodge.cris n p k P σ → PadicHodge.cris n p k P (TensorProductLifting.tw σ (te p c))) ∧ ∀ M, PadicHodge.deRhamWithHodgeTateWeights n p k P σ M →
      PadicHodge.deRhamWithHodgeTateWeights n p k P (TensorProductLifting.tw σ (te p c)) fun j => (M j).map (· - c) := by
  have hL := PadicHodge.local_admissibility_laws p
  have e' : ∀ j : Qb →+* PadicHodge.Qp p, ∀ g ∈ PadicHodge.localGaloisComap j k P, (PadicHodge.localPullbackRep j (TensorProductLifting.tw σ (te p c)) g).val =
      ((PadicHodge.epsL g ^ c : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) • (PadicHodge.localPullbackRep j σ g).val := fun j g _ => by
    have h1 := coe_cyclotomicPower (p := p) c (PadicHodge.res j g)
    rw [PadicHodge.eps_res] at h1
    ext x y
    simp only [PadicHodge.localPullbackRep, gen, TensorProductLifting.tw, TensorProductLifting.dg, map_mul, Units.val_mul, Matrix.GeneralLinearGroup.val_map_apply]
    rw [Matrix.diagonal_map (map_zero _)]
    simp [h1, Matrix.diagonal_mul]
  have t := fun j => hL.twist n _ _ _ _ (e' j)
  exact ⟨fun x => PadicHodge.cris_mk x.1.at fun j hj => (t j).1 (x.2 j hj),
    fun M x => PadicHodge.dR_of_forall_deR_hasHT x.1.at fun j hj => ⟨(t j).2.2.1 (x.2 j hj).1,
      PadicHodge.hasHT_of_epsL_zpow_twist hL _ (e' j) (x.2 j hj).2⟩⟩

lemma red_tw (σ : Rep n (Ol p)) (θ : G → (Ol p)ˣ) (g : G) :
    (red (TensorProductLifting.tw σ θ) g).val = (IsLocalRing.residue (Ol p) (θ g : Ol p)) • (red σ g).val := by
  ext x y
  simp only [red, TensorProductLifting.tw, TensorProductLifting.dg, map_mul, Units.val_mul, Matrix.GeneralLinearGroup.val_map_apply]
  rw [Matrix.diagonal_map (map_zero _)]
  simp [Matrix.diagonal_mul]

lemma charpoly_smul_of_X_pow_sub_C {F : Type} [Field F] [Infinite F] {n : ℕ} {B : Matrix (Fin n) (Fin n) F} {c d : F}
    (c0 : c ≠ 0) (h : B.charpoly = X ^ n - C d) : (c • B).charpoly = X ^ n - C (c ^ n * d) := by
  apply Polynomial.funext
  intro x
  have e : Matrix.scalar (Fin n) x - c • B = c • (Matrix.scalar (Fin n) (x / c) - B) := by
    ext a b
    by_cases ab : a = b
    · subst ab; simp [Matrix.scalar_apply, mul_sub]; field_simp
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ ab, mul_sub]
  rw [Matrix.eval_charpoly, e, Matrix.det_smul, Fintype.card_fin, ← Matrix.eval_charpoly, h]
  simp only [eval_sub, eval_pow, eval_X, eval_C]
  rw [div_pow]
  field_simp

def bd {F : Type} [Field F] {n : ℕ} (Z : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => Z i' j') j) i

lemma bd_mul {F : Type} [Field F] {n : ℕ} (Z Z' : Matrix (Fin n) (Fin n) F) : bd Z * bd Z' = bd (Z * Z') := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [bd, Matrix.mul_apply, Fin.sum_univ_succ]

lemma bd_one {F : Type} [Field F] {n : ℕ} : bd (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [bd, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

lemma bd_tri {F : Type} [Field F] {n : ℕ} (Z Z' : Matrix (Fin n) (Fin n) F)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (h0 : ∀ a : Fin n, B a.succ 0 = 0)
    (hT : (Z * B.submatrix Fin.succ Fin.succ * Z').BlockTriangular id) :
    (bd Z * B * bd Z').BlockTriangular id := by
  intro i j hij
  revert hij
  refine Fin.cases ?_ (fun i' => ?_) i
  · intro hij; exact absurd hij (by simp)
  · refine Fin.cases ?_ (fun j' => ?_) j
    · intro _
      simp [bd, Matrix.mul_apply, Fin.sum_univ_succ, h0]
    · intro hij
      have := hT (show id j' < id i' by simpa using hij)
      simpa [bd, Matrix.mul_apply, Fin.sum_univ_succ] using this

theorem tri {F : Type} [Field F] [IsAlgClosed F] : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    ∃ Y : GL (Fin n) F, (Y.val * A * Y⁻¹.val).BlockTriangular id := by
  intro n
  induction n with
  | zero => exact fun A => ⟨1, fun i => i.elim0⟩
  | succ n ih =>
    intro A
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv' : A *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h; exact hv.2 (funext h)
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.updateCol 1 i v
    let W := U.submatrix id (Equiv.swap 0 i)
    have dU : U.det = v i := by
      rw [← Matrix.cramer_apply, Matrix.cramer_one]; rfl
    have dW : W.det ≠ 0 := by
      have := Matrix.det_permute' (Equiv.swap 0 i) U
      simp only [W]
      rw [this, dU]
      refine mul_ne_zero ?_ hi
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 i)) with e | e <;> simp [e]
    let Y : GL (Fin (n + 1)) F := Matrix.GeneralLinearGroup.mkOfDetNeZero W dW
    have c0 : Y.val *ᵥ Pi.single 0 1 = v := by
      rw [Matrix.mulVec_single_one]
      funext a
      show U a (Equiv.swap 0 i 0) = v a
      simp [U]
    have inv0 : Y⁻¹.val *ᵥ v = Pi.single 0 1 := by
      rw [← c0, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    set B := Y⁻¹.val * A * Y.val with hB
    have b0 : B *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
      rw [hB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, c0, hv', Matrix.mulVec_smul, inv0]
    have h0 : ∀ a : Fin n, B a.succ 0 = 0 := fun a => by
      have := congrFun b0 a.succ
      rw [Matrix.mulVec_single_one] at this
      simpa [Fin.succ_ne_zero] using this
    obtain ⟨Z, hZ⟩ := ih (B.submatrix Fin.succ Fin.succ)
    let Zb' : GL (Fin (n + 1)) F := ⟨bd Z.val, bd Z⁻¹.val,
      by rw [bd_mul, ← Units.val_mul]; simp [bd_one], by rw [bd_mul, ← Units.val_mul]; simp [bd_one]⟩
    refine ⟨Zb' * Y⁻¹, ?_⟩
    have := bd_tri Z.val Z⁻¹.val B h0 hZ
    have e : (Zb' * Y⁻¹).val * A * (Zb' * Y⁻¹)⁻¹.val = bd Z.val * B * bd Z⁻¹.val := by
      rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, hB]
      simp only [Matrix.mul_assoc]
      rfl
    rwa [e]

end ha2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2
variable {t m h Cc u : ℕ} [Fact t.Prime] {K : Fld} {Q : Ideal Zb} {a : ℤ} {ρ : Rep m (Ol t)}

def FLc (m h Cc : ℕ) : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb)
  (σ : Rep m (Ol l)) (μ : Fin m → ℕ) (X : GL (Fin m) (kl l)), Cc < l → LocalLiftingRing.At l k P → Dec P ≤ Gal k →
  (∀ i, μ i ≤ h) → PadicHodge.D.cris m l k P σ →
  (PadicHodge.D.dR m l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ)) →
  (∀ g ∈ loc k P, (LocalLiftingRing.cj X (red σ) g).val.BlockTriangular id) →
  ∀ g ∈ Ine P, ∀ ε : Ol l, (ε : Ql l) * eps l g = 1 →
    (red σ g).val.charpoly = ∏ i, (Polynomial.X - Polynomial.C (IsLocalRing.residue (Ol l) ε ^ μ i))

lemma range_fin (m : ℕ) : (Finset.univ : Finset (Fin m)).val.map (fun i : Fin m => i.val) = Multiset.range m := by
  rw [← Finset.range_val, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.map_val]
  rfl

lemma res_eps (g : G) : IsLocalRing.residue (Ol t) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ t g : Ol t) =
    ZMod.castHom (dvd_refl t) (kl t) (modCyclotomicCharacter t g : ZMod t) := by
  obtain ⟨e, he, he'⟩ := eps_res (l := t) g
  rw [← he']
  congr 1
  exact Subtype.ext ((WeilDeligneTheory.A.coe_integralCyclotomicCharacter g).trans he.symm)

lemma prim_eps {g : G} (ho : orderOf (modCyclotomicCharacter t g) = m) :
    IsPrimitiveRoot (IsLocalRing.residue (Ol t) ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ t g)⁻¹ : (Ol t)ˣ).val) m := by
  have h1 : IsPrimitiveRoot (modCyclotomicCharacter t g) m := ho ▸ IsPrimitiveRoot.orderOf _
  have h2 : IsPrimitiveRoot (modCyclotomicCharacter t g : ZMod t) m := IsPrimitiveRoot.coe_units_iff.2 h1
  have h3 := (h2.map_of_injective (f := ZMod.castHom (dvd_refl t) (kl t)) (RingHom.injective _))
  rw [← res_eps] at h3
  have h4 := h3.inv
  have e : IsLocalRing.residue (Ol t) ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ t g)⁻¹ : (Ol t)ˣ).val *
      IsLocalRing.residue (Ol t) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ t g : Ol t) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [eq_inv_of_mul_eq_one_left e]
  exact h4

lemma tri_tw {Y : GL (Fin m) (kl t)} (θ : G → (Ol t)ˣ) {g : G}
    (h : (LocalLiftingRing.cj Y (red ρ) g).val.BlockTriangular id) :
    (LocalLiftingRing.cj Y (red (TensorProductLifting.tw ρ θ)) g).val.BlockTriangular id := fun i j hij => by
  have := h hij
  have e : (LocalLiftingRing.cj Y (red (TensorProductLifting.tw ρ θ)) g).val = (IsLocalRing.residue (Ol t) (θ g : Ol t)) •
      (LocalLiftingRing.cj Y (red ρ) g).val := by
    simp only [LocalLiftingRing.cj, Units.val_mul]
    rw [red_tw, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Matrix.smul_apply, this, smul_zero]

lemma wt_tw {a : ℤ} : (fun _ : Qb →+* Ql t => ((Multiset.range m).map fun j : ℕ => a + u * j).map (· - a)) =
    fun _ => Finset.univ.val.map fun i : Fin m => ((u * i.val : ℕ) : ℤ) := by
  funext _
  rw [Multiset.map_map, ← range_fin, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp

lemma charpoly_red_inertia_eq_X_pow_sub_C (hC : FLc m h Cc) (Ct : Cc < t) (at' : LocalLiftingRing.At t K Q) (dk : Dec Q ≤ Gal K) (m0 : 0 < m)
    (hu : u * m ≤ h) (co : u.Coprime m) (cr : PadicHodge.D.cris m t K Q ρ)
    (dr : PadicHodge.D.dR m t K Q ρ fun _ => (Multiset.range m).map fun j : ℕ => a + u * j)
    (Y : GL (Fin m) (kl t)) (tri : ∀ g ∈ loc K Q, (LocalLiftingRing.cj Y (red ρ) g).val.BlockTriangular id)
    {g : G} (hg : g ∈ Ine Q) (ho : orderOf (modCyclotomicCharacter t g) = m) :
    ∃ c : kl t, c ≠ 0 ∧ (red ρ g).val.charpoly = X ^ m - C c := by
  set σ := TensorProductLifting.tw ρ (te t a) with hσ
  have c1 : PadicHodge.D.cris m t K Q σ := (tw_of a ρ).1 cr
  have d1 := (tw_of a ρ).2 _ dr
  have d2 : PadicHodge.D.dR m t K Q σ fun _ => Finset.univ.val.map fun i : Fin m => ((u * i.val : ℕ) : ℤ) :=
    wt_tw (t := t) (a := a) ▸ d1
  have tr2 : ∀ g ∈ loc K Q, (LocalLiftingRing.cj Y (red σ) g).val.BlockTriangular id := fun g hg =>
    tri_tw _ (tri g hg)
  have he : ((((WeilDeligneTheory.A.integralCyclotomicCharacter₂ t g)⁻¹ : (Ol t)ˣ).val : Ol t) : Ql t) * eps t g = 1 := by
    rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, ← MulMemClass.coe_mul, Units.inv_mul]; rfl
  have key := hC t K Q σ (fun i => u * i.val) Y Ct at' dk
    (fun i => (Nat.mul_le_mul_left u i.2.le).trans hu) c1 d2 tr2 g hg _ he
  set w := IsLocalRing.residue (Ol t) ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ t g)⁻¹ : (Ol t)ˣ).val with hw
  have pw : IsPrimitiveRoot w m := prim_eps ho
  have pz : IsPrimitiveRoot (w ^ u) m := pw.pow_of_coprime u co
  have e1 : (red σ g).val.charpoly = X ^ m - C 1 := by
    rw [key, X_pow_sub_C_eq_prod pz m0 (one_pow m), ← Fin.prod_univ_eq_prod_range
      (fun i => (X - C ((w ^ u) ^ i * 1) : (kl t)[X])) m]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_one, pow_mul]
  set d := IsLocalRing.residue (Ol t) (te t a g : Ol t) with hd
  have d0 : d ≠ 0 := fun e => by
    have := (te t a g).isUnit.map (IsLocalRing.residue (Ol t))
    rw [← hd, e] at this
    exact not_isUnit_zero this
  have e2 : (red ρ g).val = d⁻¹ • (red σ g).val := by
    rw [red_tw, ← hd, smul_smul, inv_mul_cancel₀ d0, one_smul]
  refine ⟨d⁻¹ ^ m * 1, by simp [d0], ?_⟩
  rw [e2]
  exact charpoly_smul_of_X_pow_sub_C (inv_ne_zero d0) e1

end ha2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2
variable {l m : ℕ} [Fact l.Prime]

section unip
variable {k : Type} [Field k] {i₀ i₁ : Fin m}

def v2 (i₀ i₁ : Fin m) (c : k) : Fin m → k := Pi.single i₀ 1 + Pi.single i₁ c

lemma v2_dot (h : i₀ ≠ i₁) (c d : k) : v2 i₀ i₁ d ⬝ᵥ v2 i₀ i₁ c = 1 + d * c := by
  simp [v2, add_dotProduct, dotProduct_add, h, h.symm]

lemma v2_map (ψ : k →+* k) (c : k) : ψ ∘ v2 i₀ i₁ c = v2 i₀ i₁ (ψ c) := by
  funext x
  simp only [v2, Function.comp, Pi.add_apply, map_add]
  congr 1 <;> simp [Pi.single_apply, apply_ite ψ]

def nn (i₀ i₁ : Fin m) (a c d : k) : Matrix (Fin m) (Fin m) k :=
  a • Matrix.vecMulVec (v2 i₀ i₁ c) (v2 i₀ i₁ d)

lemma nn_sq (h : i₀ ≠ i₁) {a c d : k} (e : 1 + d * c = 0) : nn i₀ i₁ a c d * nn i₀ i₁ a c d = 0 := by
  have V : Matrix.vecMulVec (v2 i₀ i₁ c) (v2 i₀ i₁ d) * Matrix.vecMulVec (v2 i₀ i₁ c) (v2 i₀ i₁ d) = 0 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have : ∑ j, v2 i₀ i₁ c x * v2 i₀ i₁ d j * (v2 i₀ i₁ c j * v2 i₀ i₁ d y) =
        v2 i₀ i₁ c x * (v2 i₀ i₁ d ⬝ᵥ v2 i₀ i₁ c) * v2 i₀ i₁ d y := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, v2_dot h, e]; simp
  rw [nn, Matrix.smul_mul, Matrix.mul_smul, V]; simp

lemma nn_map (ψ : k →+* k) (a c d : k) :
    (nn i₀ i₁ a c d).map ψ = nn i₀ i₁ (ψ a) (ψ c) (ψ d) := by
  ext x y
  have e1 := congrFun (v2_map (i₀ := i₀) (i₁ := i₁) ψ c) x
  have e2 := congrFun (v2_map (i₀ := i₀) (i₁ := i₁) ψ d) y
  simp only [Function.comp] at e1 e2
  simp [nn, Matrix.vecMulVec_apply, e1, e2]

lemma nn_tr (a c d : k) : (nn i₀ i₁ a c d)ᵀ = nn i₀ i₁ a d c := by
  ext x y
  simp [nn, Matrix.vecMulVec_apply, mul_comm]

lemma nn_neg (a c d : k) : nn i₀ i₁ (-a) c d = - nn i₀ i₁ a c d := by
  simp [nn]

def uu (h : i₀ ≠ i₁) (a c d : k) (e : 1 + d * c = 0) : GL (Fin m) k :=
  ⟨1 + nn i₀ i₁ a c d, 1 - nn i₀ i₁ a c d,
    by rw [add_mul, mul_sub, mul_sub, nn_sq h e]; simp,
    by rw [sub_mul, mul_add, mul_add, nn_sq h e]; simp⟩

lemma unipotentElement_val (h : i₀ ≠ i₁) (a c d : k) (e : 1 + d * c = 0) : (uu h a c d e).val = 1 + nn i₀ i₁ a c d := rfl
lemma unipotentElement_inv_val (h : i₀ ≠ i₁) (a c d : k) (e : 1 + d * c = 0) : (uu h a c d e)⁻¹.val = 1 - nn i₀ i₁ a c d := rfl

lemma unipotentElement_det (h : i₀ ≠ i₁) {a c d : k} (e : 1 + d * c = 0) : (uu h a c d e).val.det = 1 := by
  have : (uu h a c d e).val = 1 + Matrix.replicateCol Unit (a • v2 i₀ i₁ c) *
      Matrix.replicateRow Unit (v2 i₀ i₁ d) := by
    show 1 + nn i₀ i₁ a c d = _
    rw [nn, Matrix.vecMulVec_eq Unit]
    congr 1
    ext x y
    simp [Matrix.mul_apply, mul_assoc]
  rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, v2_dot h, e]
  simp

lemma unipotentElement_ne_one (h : i₀ ≠ i₁) {a c d : k} (a0 : a ≠ 0) (e : 1 + d * c = 0) : uu h a c d e ≠ 1 := fun e' => by
  have := congrArg (fun M : GL (Fin m) k => M.val i₀ i₀) e'
  simp [uu, nn, v2, Matrix.vecMulVec_apply, h] at this
  exact a0 this

lemma unipotentElement_pow_char (h : i₀ ≠ i₁) {a c d : k} (e : 1 + d * c = 0) [CharP k l] : uu h a c d e ^ l = 1 := by
  have key : ∀ n : ℕ, (uu h a c d e ^ n).val = 1 + (n : k) • nn i₀ i₁ a c d := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      show _ * (1 + nn i₀ i₁ a c d) = _
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, nn_sq h e, smul_zero, add_zero,
        Nat.cast_succ, add_smul, one_smul]
      abel
  exact Units.ext (by rw [key]; simp)

end unip

lemma fix_unip {f : ℕ} {F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)} (m2 : 2 ≤ m) (h23 : 23 ≤ l ^ f)
    (kind : LarsenPink.Kind (l ^ f) F') : ∃ n : GL (Fin m) (kl l), F' n = n ∧ n.val.det = 1 ∧ n ≠ 1 ∧ n ^ l = 1 := by
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  set i₀ : Fin m := ⟨0, by omega⟩
  set i₁ : Fin m := ⟨1, by omega⟩
  have : ExpChar (kl l) l := ExpChar.prime Fact.out
  let ψ : kl l →+* kl l := iterateFrobenius (kl l) l f
  have ψd : ∀ x, ψ x = x ^ l ^ f := fun x => iterateFrobenius_def _ _ _
  rcases kind with kd | kd
  · have e : (1 : kl l) + -1 * 1 = 0 := by ring
    refine ⟨uu h01 1 1 (-1) e, Units.ext ?_, unipotentElement_det h01 e, unipotentElement_ne_one h01 one_ne_zero e, unipotentElement_pow_char h01 e⟩
    rw [kd, unipotentElement_val]
    have : (1 + nn i₀ i₁ (1 : kl l) 1 (-1)).map (· ^ l ^ f) = (1 + nn i₀ i₁ (1 : kl l) 1 (-1)).map ψ :=
      congrArg _ (funext fun x => (ψd x).symm)
    rw [this]
    change ψ.mapMatrix _ = _
    rw [map_add, map_one]
    change 1 + (nn i₀ i₁ 1 1 (-1)).map ψ = _
    rw [nn_map]; simp
  · have q1 : 0 < l ^ f - 1 := by omega
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : kl l) (n := l ^ f + 1) (by omega)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : kl l) q1
    have c0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hc
      exact neg_ne_zero.2 one_ne_zero hc.symm
    have a0 : a ≠ 0 := by
      rintro rfl
      rw [zero_pow q1.ne'] at ha
      exact neg_ne_zero.2 one_ne_zero ha.symm
    have e : 1 + ψ c * c = 0 := by rw [ψd, ← pow_succ, hc]; ring
    have m1 : ψ (-1) = -1 := by simp
    have ψψ : ψ (ψ c) = c := by
      have h1 : ψ (c ^ (l ^ f + 1)) = -1 := by rw [hc, m1]
      rw [map_pow, pow_succ] at h1
      have h2 : ψ (ψ c) * ψ c = c * ψ c := by
        have a1 : ψ (ψ c) * ψ c = -1 := by rw [ψd (ψ c)]; exact h1
        have a2 : c * ψ c = -1 := by rw [ψd, mul_comm, ← pow_succ]; exact hc
        rw [a1, a2]
      exact mul_right_cancel₀ (by rw [ψd]; exact pow_ne_zero _ c0) h2
    have ψa : ψ a = -a := by
      rw [ψd, show l ^ f = l ^ f - 1 + 1 by omega, pow_succ, ha]; ring
    refine ⟨uu h01 a c (ψ c) e, Units.ext ?_, unipotentElement_det h01 e, unipotentElement_ne_one h01 a0 e, unipotentElement_pow_char h01 e⟩
    rw [kd, unipotentElement_inv_val, unipotentElement_val]
    have : (1 - nn i₀ i₁ a c (ψ c)).map (· ^ l ^ f) = (1 - nn i₀ i₁ a c (ψ c)).map ψ :=
      congrArg _ (funext fun x => (ψd x).symm)
    rw [this]
    change (ψ.mapMatrix _)ᵀ = _
    rw [map_sub, map_one]
    change (1 - (nn i₀ i₁ a c (ψ c)).map ψ)ᵀ = _
    rw [nn_map, ψa, ψψ, nn_neg, sub_neg_eq_add, Matrix.transpose_add, Matrix.transpose_one, nn_tr]

lemma big_unip (m2 : 2 ≤ m) {S : Set (GL (Fin m) (kl l))} (hS : TameTaylorWilesSystems.IsBigSimpleModCentre S) :
    ∃ g ∈ S, g ≠ 1 ∧ g ^ l = 1 := by
  obtain ⟨f, F', N₀, H, H₁, Xc, h23, kind, hN, hH, hH1, -, nle, -⟩ := hS
  obtain ⟨n, n1, n2, n3, n4⟩ := fix_unip m2 h23 kind
  have hn : n ∈ N₀ := by
    rw [hN]
    exact Subgroup.mem_inf.2 ⟨n1, MonoidHom.mem_ker.2 (Units.ext n2)⟩
  have := nle hn
  rw [hH1] at this
  obtain ⟨g, hg, rfl⟩ := this
  refine ⟨g, hH ▸ hg, fun e => n3 (by rw [e]; simp), ?_⟩
  have e2 : (MulAut.conj Xc).toMonoidHom (g ^ l) = 1 := by rw [map_pow]; exact n4
  exact (map_eq_one_iff _ (MulAut.conj Xc).injective).1 e2

lemma mono_ord (ml : m < l) {A : GL (Fin m) (kl l)} {τ} (hτ : LarsenPink.Mono A τ) (c1 : A ^ l = 1) : A = 1 := by
  have τ1 : τ = 1 := by
    have := LarsenPink.gal_mono_pow hτ l
    rw [c1] at this
    exact ImprimitiveImage.perm_eq_one _ (LarsenPink.gal_mono_uniq this LarsenPink.gal_mono_one)
      (LarsenPink.gal_fact_cop Fact.out ml)
  rw [τ1] at hτ
  have hd := ha.diag_of_mono hτ
  apply Units.ext
  rw [hd, Units.val_one, ← Matrix.diagonal_one]
  congr 1; funext i
  have h2 : (A ^ l).val i i = (1 : GL (Fin m) (kl l)).val i i := by rw [c1]
  rw [Units.val_pow_eq_pow_val, hd, Matrix.diagonal_pow, Matrix.diagonal_apply_eq,
    Units.val_one, Matrix.one_apply_eq] at h2
  have h2' : A.val i i ^ l = 1 := h2
  have h3 : (A.val i i - 1) ^ l = 0 := by rw [sub_pow_char, h2', one_pow, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : l.Prime).ne_zero |>.1 h3)

end ha2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2
variable {l m : ℕ} [Fact l.Prime] {K : Fld} {P : Ideal Zb} {ι : Ql l ≃+* ℂ} {r : Rep m (Ol l)} {s : ℕ}

def hom (hr : IsHom (Gal K) r) : Gal K →* GL (Fin m) (kl l) :=
  MonoidHom.mk' (fun g => red r g) fun a b => hr.red a a.2 b b.2

lemma hom_range (hr : IsHom (Gal K) r) : ((hom hr).range : Set _) = red r '' (Gal K : Set G) :=
  (Set.image_eq_range (red r) (Gal K)).symm

lemma gm (hm : m.Prime) (m2 : m ≠ 2) : LarsenPink.GroupMain m (LarsenPinkRootElements.J m) := by
  rw [LarsenPinkRootElements.J, dif_pos ⟨hm, m2⟩]; exact (LarsenPinkRootElements.groupMain hm m2).choose_spec

lemma bigImage_or_monomial (fd : FiniteDimensional ℚ K) (hr : IsRep (Gal K) r) (hm : m.Prime) (m2 : m ≠ 2)
    (hTy : TyG ι K P r s) : TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal K : Set G)) ∨
      ∃ Y : GL (Fin m) (kl l), ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red r g * Y⁻¹) τ := by
  obtain ⟨sp, sJ, sl, hP, hl, ϑ, T, sc, hso, tI⟩ := hTy
  have m3 : 3 ≤ m := by have := hm.two_le; omega
  have := fd; have := nf K; have := hP
  obtain ⟨φ, hφ⟩ := exists_frob K P
  obtain ⟨x, hx, hxo⟩ := T.2.2.2
  have h1 : ϑ x ^ s = 1 := by rw [← hxo]; exact pow_orderOf_eq_one _
  have h2 : ϑ x ≠ 1 := fun h => sp.one_lt.ne' (by rw [← hxo, h, orderOf_one])
  obtain ⟨X, ζ, hζ, hX⟩ := ha.red_conj_diagonal_of_inertial_type tI hm.one_lt.le sp sl.symm hso hx h1 h2
  obtain ⟨hc', ht⟩ := ha.frob_rel fd hP T sc hφ hx
  have hp := ha.red_eq_pow_of_inertial_type tI hc' hx ht
  by_cases H : ∃ g ∈ Gal K, ¬ ∃ τ, LarsenPink.Mono (X * red r g * X⁻¹) τ
  · left
    have hΓ := hom_range hr.1
    have fΓ : Finite (hom hr.1).range := (hΓ ▸ TensorProductLifting.fin_img fd hr).to_subtype
    set Γ := (hom hr.1).range.map (MulAut.conj X).toMonoidHom with hΓd
    have mem : ∀ a ∈ Gal K, X * red r a * X⁻¹ ∈ Γ := fun a ha => ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
    have fin : Finite Γ := Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
    have con := gm hm m2 l s (GaloisComparison.qq K P) (kl l) Γ _ _ ζ Fact.out
      (fun c => by
        obtain ⟨n, hn, e⟩ := GaloisComparison.fin_order_kl c
        exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero (by
          rintro rfl; exact (Fact.out : l.Prime).ne_one (by simpa using hn)), e⟩)
      fin sp (lt_of_le_of_lt (le_max_left _ _) sJ) (lt_of_le_of_lt (le_max_right _ _) sJ)
      hso hζ hX (mem x hx.2) (mem φ hφ.1) (by
        rw [conj_pow, ← hp, hr.1.red _ (mul_mem hφ.1 hx.2) _ (inv_mem hφ.1), hr.1.red _ hφ.1 _ hx.2,
          hr.1.red.inv hφ.1]
        group) (by obtain ⟨h, hh, hn⟩ := H; exact ⟨_, mem h hh, hn⟩)
    have b1 := (TameTaylorWilesSystems.adAll.2.2.2.2.2.2.2 m l Γ m3).1 s fin con
    have b2 := (TameTaylorWilesSystems.adAll.2.1 m l _).2.2 X⁻¹ |>.2 b1
    convert b2 using 1
    ext g
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, mem a ha, by group⟩
    · rintro ⟨_, ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨a, ha, by simp [hom]; group⟩
  · right
    push Not at H
    exact ⟨X, fun g hg => by
      by_contra c
      exact c (H g hg)⟩

lemma big_up (fd : FiniteDimensional ℚ K) (hr : IsRep (Gal K) r) (hm : m.Prime) (m2 : m ≠ 2)
    (hTy : TyG ι K P r s) (ml : m < l)
    (hB : TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal K ⊓ Gal (cyc l) : Subgroup G))) : TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal K : Set G)) := by
  rcases bigImage_or_monomial fd hr hm m2 hTy with h | ⟨Y, hY⟩
  · exact h
  exfalso
  obtain ⟨_, ⟨g, hg, rfl⟩, g1, gl⟩ := big_unip hm.two_le hB
  obtain ⟨τ, hτ⟩ := hY g hg.1
  have := mono_ord ml hτ (by rw [conj_pow, gl]; group)
  have e := congrArg (fun M => Y⁻¹ * M * Y) this
  exact g1 (by simpa [mul_assoc] using e)

end ha2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2

section
variable {I : Type} [Group I] (U : Subgroup I) [Finite (I ⧸ U)] (s : I)

lemma cyc_idx (H : ∀ g : I, ∃ n : ℤ, ∀ x : I ⧸ U, g • x = s ^ n • x) :
    (∀ k : ℕ, s ^ k ∈ U → U.index ∣ k) ∧ s ^ U.index ∈ U ∧ ∀ g : I, g ^ U.index ∈ U := by
  set b : I ⧸ U := ((1 : I) : I ⧸ U) with hb
  have mem : ∀ y : I, y • b = b ↔ y ∈ U := fun y => by
    rw [hb, ← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]
  have gb : ∀ g : I, g • b = (g : I ⧸ U) := fun g => by
    rw [hb, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  have orb : ∀ x : I ⧸ U, x ∈ MulAction.orbit (Subgroup.zpowers s) b := fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, hn⟩ := H g
    exact ⟨⟨s ^ n, Subgroup.zpow_mem_zpowers s n⟩, (hn b).symm.trans (gb g)⟩
  have := Fintype.ofFinite (I ⧸ U)
  have := Fintype.ofFinite (MulAction.orbit (Subgroup.zpowers s) b)
  have e : Function.minimalPeriod (s • ·) b = U.index := by
    rw [MulAction.minimalPeriod_eq_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv orb)
  have it : ∀ k : ℕ, (s • · : I ⧸ U → I ⧸ U)^[k] b = s ^ k • b := fun k => congrFun (smul_iterate s k) b
  have sU : s ^ U.index ∈ U := by
    have := Function.isPeriodicPt_minimalPeriod (s • ·) b
    rw [e, Function.IsPeriodicPt, Function.IsFixedPt, it] at this
    exact (mem _).1 this
  refine ⟨fun k hk => ?_, sU, fun g => ?_⟩
  · rw [← e]
    apply Function.IsPeriodicPt.minimalPeriod_dvd
    rw [Function.IsPeriodicPt, Function.IsFixedPt, it]
    exact (mem _).2 hk
  · obtain ⟨n, hn⟩ := H g
    have pw : ∀ (j : ℕ) (x : I ⧸ U), g ^ j • x = (s ^ n) ^ j • x := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro x; rw [pow_succ, pow_succ, mul_smul, mul_smul, hn, ih]
    rw [← mem, pw, mem, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact U.zpow_mem sU n
end

variable {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb}

def act (k : Fld) (P : Ideal Zb) (g : G) : Equiv.Perm (Ine P ⧸ (Gal k).subgroupOf (Ine P)) :=
  if h : g ∈ Ine P then MulAction.toPermHom (Ine P) _ ⟨g, h⟩ else 1

lemma act_mem {g : G} (h : g ∈ Ine P) : act k P g = MulAction.toPermHom (Ine P) _ ⟨g, h⟩ := dif_pos h

lemma act_hom : IsHom (Ine P) (act k P) := fun a ha b hb => by
  rw [act_mem ha, act_mem hb, act_mem (mul_mem ha hb), ← map_mul]; rfl

lemma act_one {g : G} (h : g ∈ Ine P) (h1 : act k P g = 1) : g ∈ Gal k := by
  have e := congrArg (fun σ : Equiv.Perm _ => σ ((1 : Ine P) : Ine P ⧸ (Gal k).subgroupOf (Ine P))) h1
  simp only [act_mem h] at e
  have e2 : (⟨g, h⟩ : Ine P) • (((1 : Ine P) : Ine P ⧸ (Gal k).subgroupOf (Ine P))) = ((1 : Ine P) : Ine P ⧸ (Gal k).subgroupOf (Ine P)) := e
  rw [← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient] at e2
  exact e2

lemma act_tr {N : Fld} (le : k ≤ N) (nm : ∀ g : G, ∀ n ∈ Gal N, g * n * g⁻¹ ∈ Gal N) {g : G}
    (hg : g ∈ Ine P) (h : g ∈ Gal N) : act k P g = 1 := by
  rw [act_mem hg]
  ext x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  show (⟨g, hg⟩ : Ine P) • (y : Ine P ⧸ (Gal k).subgroupOf (Ine P)) = _
  rw [MulAction.Quotient.smul_coe, smul_eq_mul]
  simp only [Equiv.Perm.coe_one, id_eq]
  refine QuotientGroup.eq.2 ?_
  rw [Subgroup.mem_subgroupOf]
  have := nm (y : G)⁻¹ g⁻¹ (inv_mem h)
  rw [inv_inv] at this
  have e := Gal_anti le this
  simpa [mul_assoc] using e

lemma act_pow (fin : Finite (Ine P ⧸ (Gal k).subgroupOf (Ine P))) (g : G) :
    act k P g ^ ((Gal k).relIndex (Ine P)).factorial = 1 := by
  have := Fintype.ofFinite (Ine P ⧸ (Gal k).subgroupOf (Ine P))
  have e : Nat.card (Equiv.Perm (Ine P ⧸ (Gal k).subgroupOf (Ine P))) = ((Gal k).relIndex (Ine P)).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Subgroup.relIndex, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card]
  rw [← e]
  exact pow_card_eq_one'

lemma tame_idx (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (fk : FiniteDimensional ℚ k) {e : ℕ}
    (he : e = (Gal k).relIndex (Ine P)) (e0 : 0 < e) (el : e < l) {s : G} (hs : LarsenPink.Gen P l s) :
    (∀ c : ℕ, s ^ c ∈ Gal k → e ∣ c) ∧ s ^ e ∈ Gal k ∧ (∀ g ∈ Ine P, g ^ e ∈ Gal k) ∧
      ∀ N' : Fld, k ≤ N' → (∀ g : G, ∀ n ∈ Gal N', g * n * g⁻¹ ∈ Gal N') → ∀ w ∈ Ine P, ∀ b : ℕ,
        w ^ l ^ b ∈ Gal N' → w ∈ Gal k := by
  have lp : l.Prime := Fact.out
  have fi : ((Gal k).subgroupOf (Ine P)).FiniteIndex := ⟨by
    show (Gal k).relIndex (Ine P) ≠ 0
    omega⟩
  have fin : Finite (Ine P ⧸ (Gal k).subgroupOf (Ine P)) := inferInstance
  have cop : e.factorial.Coprime l := (LarsenPink.gal_fact_cop lp el).symm
  obtain ⟨N, fN, le, nm⟩ := exists_normal k
  have tame := ((LarsenPink.tameStruct P l hP lp hl).2 _ e.factorial (act k P) N cop act_hom
    (fun g _ => he ▸ act_pow fin g) fN (fun g hg => act_tr le nm hg.1 hg.2)).1 s hs
  let s' : Ine P := ⟨s, hs.1⟩
  have H : ∀ g : Ine P, ∃ n : ℤ, ∀ x : Ine P ⧸ (Gal k).subgroupOf (Ine P), g • x = s' ^ n • x := fun g => by
    obtain ⟨n, hn⟩ := tame g g.2
    refine ⟨n, fun x => ?_⟩
    have e1 : MulAction.toPermHom (Ine P) (Ine P ⧸ (Gal k).subgroupOf (Ine P)) g =
        MulAction.toPermHom (Ine P) _ (s' ^ n) := by
      rw [map_zpow]
      have := hn
      simp only [act_mem hs.1, act_mem g.2] at this
      exact this.symm
    exact congrArg (fun σ : Equiv.Perm _ => σ x) e1
  obtain ⟨c1, c2, c3⟩ := cyc_idx _ s' H
  have ie : ((Gal k).subgroupOf (Ine P)).index = e := he.symm
  rw [ie] at c1 c2 c3
  refine ⟨fun c hc => c1 c (by rw [Subgroup.mem_subgroupOf]; simpa [s'] using hc), ?_, fun g hg => ?_,
    fun N' le' nm' w hw b hb => ?_⟩
  · have := Subgroup.mem_subgroupOf.1 c2
    simpa [s'] using this
  · have := Subgroup.mem_subgroupOf.1 (c3 ⟨g, hg⟩)
    simpa using this
  · have a1 : act k P w ^ l ^ b = 1 := by
      rw [← act_hom.pow hw]
      exact act_tr le' nm' (pow_mem hw _) hb
    have a2 : act k P w ^ e.factorial = 1 := he ▸ act_pow fin w
    exact act_one hw ((pow_eq_one_iff_of_coprime (cop.symm.pow_left b)).1 ⟨a1, a2⟩)

lemma tame_triv {A : Type} [Group A] (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (fk : FiniteDimensional ℚ k)
    {e n : ℕ} (he : e = (Gal k).relIndex (Ine P)) (e0 : 0 < e) (el : e < l) {s : G} (hs : LarsenPink.Gen P l s)
    {τ : G → A} (hτ : IsHom (Gal k) τ) (cop : n.Coprime l) (hn : ∀ g ∈ Gal k, τ g ^ n = 1) {N₁ : Fld}
    (f₁ : FiniteDimensional ℚ N₁) (h₁ : ∀ g ∈ Gal N₁, g ∈ Gal k ∧ τ g = 1) (h1 : τ (s ^ e) = 1) :
    ∀ y ∈ Ine P ⊓ Gal k, τ y = 1 := by
  have lp : l.Prime := Fact.out
  obtain ⟨c1, c2, -, c4⟩ := tame_idx hP hl fk he e0 el hs
  obtain ⟨N', fN', le', nm'⟩ := @exists_normal (N₁ ⊔ k) (fd_sup f₁ fk)
  obtain ⟨e₀, he₀, W⟩ := LarsenPink.wild hP lp hl N'
  have p0 := LarsenPink.cop_pos lp he₀
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (l : Qb) p0
  have z0 := LarsenPink.root_ne lp p0 hz
  intro y hy
  have : NeZero e₀ := ⟨p0.ne'⟩
  obtain ⟨c, -, hc⟩ := (hs.2 e₀ he₀ z hz).eq_pow_of_pow_eq_one (LarsenPink.ratio_pow (g := y) lp hz)
  have pw : (s ^ c) z = (s z / z) ^ c * z := LarsenPink.pow_apply_root (by field_simp)
    (LarsenPink.inertia_fixes_root_of_unity hP lp hl he₀ (LarsenPink.ratio_pow lp hz) hs.1) c
  have sy : (s ^ c) z = y z := by rw [pw, hc]; field_simp
  have sI : s ^ c ∈ Ine P := pow_mem hs.1 c
  have wI : (s ^ c)⁻¹ * y ∈ Ine P := (Ine P).mul_mem ((Ine P).inv_mem sI) hy.1
  obtain ⟨b, hb⟩ := W z hz _ wI (by
    rw [AlgEquiv.mul_apply, ← sy]
    exact (s ^ c).symm_apply_apply z)
  have le1 : N₁ ≤ N' := le_sup_left.trans le'
  have le2 : k ≤ N' := le_sup_right.trans le'
  have wk := c4 N' le2 nm' _ wI b hb
  have sk : s ^ c ∈ Gal k := by
    have := (Gal k).mul_mem hy.2 ((Gal k).inv_mem wk)
    simpa using this
  obtain ⟨d, rfl⟩ := c1 c sk
  have t1 : τ (s ^ (e * d)) = 1 := by rw [pow_mul, hτ.pow c2, h1, one_pow]
  have t2 : τ ((s ^ (e * d))⁻¹ * y) = 1 := by
    have a1 := (h₁ _ (Gal_anti le1 hb)).2
    rw [hτ.pow wk] at a1
    exact (pow_eq_one_iff_of_coprime (cop.symm.pow_left b)).1 ⟨a1, hn _ wk⟩
  have e3 : y = s ^ (e * d) * ((s ^ (e * d))⁻¹ * y) := by group
  rw [e3, hτ _ sk _ wk, t1, t2, one_mul]

end ha2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2
variable {l m h : ℕ} [Fact l.Prime] {K k' : Fld} {R : Rep m (Ol l)} {P' : Ideal Zb}

lemma perm_data (fd : FiniteDimensional ℚ K) (hr : IsRep (Gal K) R) {Y : GL (Fin m) (kl l)}
    (hY : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red R g * Y⁻¹) τ) :
    ∃ τ : G → Equiv.Perm (Fin m), (∀ g ∈ Gal K, LarsenPink.Mono (Y * red R g * Y⁻¹) (τ g)) ∧ IsHom (Gal K) τ ∧
      ∃ N₁ : Fld, FiniteDimensional ℚ N₁ ∧ ∀ g ∈ Gal N₁, g ∈ Gal K ∧ τ g = 1 := by
  have H' : ∀ g, ∃ τ, g ∈ Gal K → LarsenPink.Mono (Y * red R g * Y⁻¹) τ := fun g => by
    by_cases b : g ∈ Gal K
    · exact (hY g b).imp fun _ c _ => c
    · exact ⟨1, fun c => absurd c b⟩
  choose τ hτ using H'
  have rm : IsHom (Gal K) fun g => Y * red R g * Y⁻¹ := fun b hb c hc => by
    simp only [hr.1.red b hb c hc]; group
  have hom : IsHom (Gal K) τ := fun b hb c hc =>
    LarsenPink.gal_mono_uniq (hτ _ (mul_mem hb hc))
      ((congrArg (LarsenPink.Mono · _) (rm b hb c hc)).mpr (LarsenPink.gal_mono_mul (hτ b hb) (hτ c hc)))
  obtain ⟨N₁, fN₁, hN₁⟩ := exists_ker fd hr
  refine ⟨τ, hτ, hom, N₁, fN₁, fun g hg => ⟨(hN₁ g hg).1, ?_⟩⟩
  have := hτ g (hN₁ g hg).1
  rw [(hN₁ g hg).2, mul_one, mul_inv_cancel] at this
  exact LarsenPink.gal_mono_uniq this LarsenPink.gal_mono_one

lemma mono_tw {Y : GL (Fin m) (kl l)} {g : G} {τ} (θ : G → (Ol l)ˣ) (h : LarsenPink.Mono (Y * red R g * Y⁻¹) τ) :
    LarsenPink.Mono (Y * red (TensorProductLifting.tw R θ) g * Y⁻¹) τ := fun i j hij => by
  have e : (Y * red (TensorProductLifting.tw R θ) g * Y⁻¹).val = (IsLocalRing.residue (Ol l) (θ g : Ol l)) •
      (Y * red R g * Y⁻¹).val := by
    simp only [Units.val_mul]
    rw [red_tw, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Matrix.smul_apply, h i j hij, smul_zero]

lemma box_tw (bx : IsCrystallineWeightsInInterval h k' P' R) : ∃ a : ℤ, TameTaylorWilesSystems.Box m (h + 1) k' P' (TensorProductLifting.tw R (te l a)) := by
  obtain ⟨cr, M, a, d, hw⟩ := bx
  refine ⟨a, (tw_of a R).1 cr, fun j => (M j).map (· - a), (tw_of a R).2 M d, fun j hj x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨h1, h2⟩ := hw j hj y hy
  constructor
  · omega
  · push_cast; omega

lemma at_l (hr : IsRep (Gal K) R) {Y : GL (Fin m) (kl l)} {τ : G → Equiv.Perm (Fin m)}
    (hτ : ∀ g ∈ Gal K, LarsenPink.Mono (Y * red R g * Y⁻¹) (τ g)) (hom : IsHom (Gal K) τ) {N₁ : Fld}
    (fN₁ : FiniteDimensional ℚ N₁) (hN₁ : ∀ g ∈ Gal N₁, g ∈ Gal K ∧ τ g = 1) (m2 : 2 ≤ m)
    (hP : P'.IsMaximal) (hl : (l : Zb) ∈ P') (le : K ≤ k') (fk : FiniteDimensional ℚ k')
    (bx : IsCrystallineWeightsInInterval h k' P' R) {e : ℕ} (he : e = (Gal k').relIndex (Ine P')) (cop : e.Coprime m.factorial)
    (bd : m.factorial * (e * (h + 1)) + 1 < l) : ∀ g ∈ Ine P' ⊓ Gal K, τ g = 1 := by
  have lp : l.Prime := Fact.out
  have f2 : 2 ≤ m.factorial := by
    have := Nat.self_le_factorial m; omega
  have e0 : 0 < e := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Nat.coprime_zero_left _ |>.1 cop
    omega)
  have b1 : m.factorial * e ≤ m.factorial * (e * (h + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have b2 : m.factorial ≤ m.factorial * e := Nat.le_mul_of_pos_right _ e0
  have b3 : e ≤ m.factorial * e := Nat.le_mul_of_pos_left _ (by omega)
  have ml : m < l := by have := Nat.self_le_factorial m; omega
  have el : e < l := by omega
  obtain ⟨s, hs⟩ := (LarsenPink.tameStruct P' l hP lp hl).1
  obtain ⟨-, c2, c3, -⟩ := tame_idx hP hl fk he e0 el hs
  obtain ⟨a, bxa⟩ := box_tw bx
  have rep : IsRep (loc k' P') (TensorProductLifting.tw R (te l a)) := bxa.1.1.2.2.2
  have ratio := TameTaylorWilesSystems.adAll.2.2.2.2.2.2.1 m (h + 1) m.factorial l k' P' _ e s fk hP hl rep bxa he (by omega)
    bd hs c2
  have sK : s ^ e ∈ Gal K := Gal_anti le c2
  have τ1 : τ (s ^ e) = 1 := LarsenPink.gal_mono_ratio ml (mono_tw (te l a) (hτ _ sK)) (by
    rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    exact fun μ μ' a1 a2 c c0 c1 => ratio μ μ' a1 a2 c c0 (c1.trans (Nat.self_le_factorial m)))
  have fN₂ := fd_sup fN₁ fk
  have pc : ∀ g ∈ Gal k', τ g ^ m.factorial = 1 := fun g _ => by
    have := pow_card_eq_one (x := τ g)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  have tr := tame_triv hP hl fk he e0 el hs (hom.mono (Gal_anti le))
    (LarsenPink.gal_fact_cop lp ml).symm pc fN₂ (N₁ := N₁ ⊔ k')
    (fun g hg => ⟨Gal_anti le_sup_right hg, (hN₁ g (Gal_anti le_sup_left hg)).2⟩) τ1
  intro g hg
  have gk := c3 g hg.1
  have := tr _ ⟨pow_mem hg.1 e, gk⟩
  rw [hom.pow hg.2] at this
  exact ImprimitiveImage.perm_eq_one _ this cop

end ha2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2
variable {l m s : ℕ} [Fact l.Prime] {K : Fld} {R : Rep m (Ol l)} {P : Ideal Zb} {ι : Ql l ≃+* ℂ}

lemma big_down (hr : IsRep (Gal K) R) (hm : m.Prime) (m2 : m ≠ 2) (hTy : TyG ι K P R s)
    (B : TameTaylorWilesSystems.IsBigSimpleModCentre (red R '' (Gal K : Set G))) :
    TameTaylorWilesSystems.IsBigSimpleModCentre (red R '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) := by
  obtain ⟨sp, -, sl, hP, hl, ϑ, T, -, hso, tI⟩ := hTy
  have m3 : 3 ≤ m := by have := hm.two_le; omega
  obtain ⟨x, hx, hxo⟩ := T.2.2.2
  have xc := ha.x_cyc hP hl hx.1
  let f := hom hr.1
  let C : Subgroup (Gal K) := (Gal K ⊓ Gal (cyc l) : Subgroup G).subgroupOf (Gal K)
  have e1 : (f.range : Set (GL (Fin m) (kl l))) = red R '' (Gal K : Set G) := hom_range hr.1
  have e2 : ((C.map f : Subgroup _) : Set (GL (Fin m) (kl l))) = red R '' (Gal K ⊓ Gal (cyc l) : Subgroup G) := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, Subgroup.mem_subgroupOf.1 ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha.1⟩, Subgroup.mem_subgroupOf.2 ha, rfl⟩
  have r := ((TameTaylorWilesSystems.adAll.2.2.2.2.2.2.2 m l f.range m3).2 (C.map f) (C.map f) (e1 ▸ B) le_rfl
    (Subgroup.map_le_range _ _) ?_ ?_).2
  · rwa [e2] at r
  · rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨a * b * a⁻¹, Subgroup.mem_subgroupOf.2 ⟨(Gal K).mul_mem ((Gal K).mul_mem a.2 b.2) ((Gal K).inv_mem a.2), ?_⟩, by simp⟩
    have hb2 := (Subgroup.mem_subgroupOf.1 hb).2
    refine mem_Gal_cyc.2 fun z hz => ?_
    have h1 : ((a : G)⁻¹ z) ^ l = 1 := by rw [← map_pow, hz, map_one]
    have h2 := mem_Gal_cyc.1 hb2 _ h1
    show (a : G) ((b : G) ((a : G)⁻¹ z)) = z
    rw [h2]
    exact (a : G).apply_symm_apply z
  · intro c
    refine ha.residual_inertia_not_mem_center tI hm.two_le sp sl.symm hso hx hxo (c ?_)
    exact ⟨⟨x, hx.2⟩, Subgroup.mem_subgroupOf.2 ⟨hx.2, xc⟩, rfl⟩

end ha2

theorem H.p92 : H.ResidualImageDichotomy := by
  intro l m h _ K ι R P e hm m2 fd hr hTy
  have m2' := hm.two_le
  refine ⟨fun bd hun hb => ?_, fun S hS hΩ => ?_⟩
  · rcases ha2.bigImage_or_monomial fd hr hm m2 hTy with B | ⟨Y, hY⟩
    · exact .inl (ha2.big_down hr hm m2 hTy B)
    obtain ⟨τ, hτ, hom, N₁, fN₁, hN₁⟩ := ha2.perm_data fd hr hY
    have ml : m < l := by
      have := Nat.self_le_factorial m
      have : m.factorial ≤ m.factorial * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    refine .inr ⟨ml, hun, Y, hY, fun P' hP' hl g hg => ?_⟩
    have gK := hun P' hP' hl hg
    have := ha2.at_l hr hτ hom fN₁ hN₁ m2' hP' hl le_rfl fd (hb P' hP' hl)
      (e := 1) (Subgroup.relIndex_eq_one.2 (hun P' hP' hl)).symm (by simp) (by simpa using bd) g ⟨hg, gK⟩
    have e := hτ g gK
    rwa [this] at e
  · rcases ha2.bigImage_or_monomial fd hr hm m2 hTy with B | ⟨Y, hY⟩
    · exact ha2.big_down hr hm m2 hTy B
    exfalso
    obtain ⟨τ, hτ, hom, N₁, fN₁, hN₁⟩ := ha2.perm_data fd hr hY
    obtain ⟨Ω, fΩ, le, rk, hΩ'⟩ := LarsenPink.gal_cut fN₁ hom hN₁
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at rk
    have dec := hΩ Ω fΩ le rk fun P' hP' off g hg => by
      refine (hΩ' g hg.2).2 ?_
      by_cases hl : (l : Zb) ∈ P'
      · obtain ⟨k', e', le', fk, bx, he, cop, bd⟩ := (hS P' hP' off).2 hl
        exact ha2.at_l hr hτ hom fN₁ hN₁ m2' hP' hl le' fk bx he cop bd g hg
      · obtain ⟨e', c, H⟩ := (hS P' hP' off).1 hl
        have h1 : (Y * red R g * Y⁻¹) ^ e' = 1 := by rw [conj_pow, H g hg]; group
        have h2 := LarsenPink.gal_mono_pow (hτ g hg.2) e'
        rw [h1] at h2
        exact ImprimitiveImage.perm_eq_one _ (LarsenPink.gal_mono_uniq h2 LarsenPink.gal_mono_one) c
    obtain ⟨sp, sJ, sl, hP, hl, ϑ, T, tc, hso, tI⟩ := hTy
    have := fd
    have := nf K
    have := hP
    obtain ⟨φ, hφ⟩ := exists_frob K P
    obtain ⟨x, hx, hxo⟩ := T.2.2.2
    obtain ⟨d, σ, hd, pr, hσ, rel⟩ := ha.mdata fd hr.1 sp sl.symm (ha.lt_of_primeOrderBound_lt sJ) hm.one_lt.le hP T tc hso tI hx
      hxo hφ hY
    have τ1 : τ φ = 1 := (hΩ' φ hφ.1).1 (dec ⟨frob_Dec hφ, hφ.1⟩)
    have σ1 : σ = 1 := by
      have := LarsenPink.gal_mono_uniq hσ (hτ φ hφ.1)
      rw [this, τ1]
    rw [σ1] at hσ
    have hD : LarsenPink.Mono (Y * red R x * Y⁻¹) 1 := fun b c e => by
      rw [hd]; exact Matrix.diagonal_apply_ne _ e
    have cm := LarsenPink.gal_diag_comm hσ hD
    have e1 : (Y * red R x * Y⁻¹) ^ GaloisComparison.qq K P = Y * red R x * Y⁻¹ := by
      have := rel.symm.trans cm
      exact mul_right_cancel this
    have e2 := congrArg Units.val e1
    rw [Units.val_pow_eq_pow_val, hd, Matrix.diagonal_pow] at e2
    replace e2 := congrFun (Matrix.diagonal_injective e2) ⟨0, hm.pos⟩
    simp only [Pi.pow_apply] at e2
    have := LarsenPink.gal_pow_inj (pr ⟨0, hm.pos⟩) hso (i := 1) (j := 0) hm.one_lt hm.pos (by simpa using e2) sp.ne_zero
    omega

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2
variable {t m h Cc u : ℕ} {K N : Fld} {Q : Ideal Zb} {a : ℤ}

def InertiaClosureOver (t : ℕ) : Subgroup G := Subgroup.closure {g | ∃ Q : Ideal Zb, Q.IsMaximal ∧ (t : Zb) ∈ Q ∧ g ∈ Ine Q}

lemma inertiaClosureOver_le {H : Subgroup G} (hH : ∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → Ine Q ≤ H) : InertiaClosureOver t ≤ H :=
  (Subgroup.closure_le _).2 fun _ ⟨Q, a, b, c⟩ => hH Q a b c

lemma mem_inertiaClosureOver (hQ : Q.IsMaximal) (tQ : (t : Zb) ∈ Q) {g : G} (hg : g ∈ Ine Q) : g ∈ InertiaClosureOver t :=
  Subgroup.subset_closure ⟨Q, hQ, tQ, hg⟩

lemma inertiaClosureOver_normal (t : ℕ) : (InertiaClosureOver t).Normal := ⟨fun n hn g => by
  have h1 : (MulAut.conj g).toMonoidHom n ∈ (InertiaClosureOver t).map (MulAut.conj g).toMonoidHom := ⟨n, hn, rfl⟩
  rw [InertiaClosureOver, MonoidHom.map_closure] at h1
  refine Subgroup.closure_le _ |>.2 ?_ h1
  rintro _ ⟨x, ⟨Q, hQ, tQ, hx⟩, rfl⟩
  refine mem_inertiaClosureOver (WeilDeligneTheory.max_smul g hQ) (Same.nat (k := ⊥) ⟨g, Gal_bot g, rfl⟩ tQ) (mem_Ine_smul.2 ?_)
  simpa [mul_assoc] using hx⟩

variable [Fact t.Prime] {ρ : Rep m (Ol t)}

lemma ex_y (tp : t.Prime) (hm : 0 < m) (tm : t ≡ 1 [MOD m]) : ∃ y : (ZMod t)ˣ, orderOf y = m := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod t)ˣ)
  have c : Nat.card (ZMod t)ˣ = t - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have d : m ∣ t - 1 := (Nat.modEq_iff_dvd' tp.one_lt.le).1 tm.symm
  obtain ⟨b, hb⟩ := d
  have t1 : 0 < t - 1 := by have := tp.one_lt; omega
  have b0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  refine ⟨a ^ b, ?_⟩
  rw [orderOf_pow_of_dvd b0.ne' ⟨m, by rw [ha, c, hb, mul_comm]⟩, ha, c, hb]
  exact Nat.mul_div_cancel _ b0

lemma ex_g (tp : t.Prime) (y : (ZMod t)ˣ) : ∃ g : G, modCyclotomicCharacter t g = y := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb t
  have co : (y : ZMod t).val.Coprime t := ZMod.val_coe_unit_coprime y
  have h2 := hζ.pow_of_coprime _ co
  have c : IsConjRoot ℚ ζ (ζ ^ (y : ZMod t).val) := by
    rw [IsConjRoot, ← Polynomial.cyclotomic_eq_minpoly_rat hζ tp.pos,
      ← Polynomial.cyclotomic_eq_minpoly_rat h2 tp.pos]
  obtain ⟨g, hg⟩ := isConjRoot_iff_exists_algEquiv.1 c.symm
  refine ⟨g, Units.ext ?_⟩
  have e : (modCyclotomicCharacter t g : ZMod t) = (y : ZMod t).val := modCyclotomicCharacter_eq₂ fun z hz => by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, hg, ← pow_mul, ← pow_mul, mul_comm]
  rw [e]; simp

lemma ex_g0 (hCT : ha.CycTot) (tp : t.Prime) (hQ : Q.IsMaximal) (tQ : (t : Zb) ∈ Q) (hm : 0 < m)
    (tm : t ≡ 1 [MOD m]) : ∃ g ∈ Ine Q, orderOf (modCyclotomicCharacter t g) = m := by
  obtain ⟨y, hy⟩ := ex_y tp hm tm
  obtain ⟨g, rfl⟩ := ex_g tp y
  obtain ⟨i, hi, hc⟩ := hCT t tp Q hQ tQ g
  refine ⟨i, hi, ?_⟩
  have := modCyclotomicCharacter_one hc
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  rw [this, hy]

lemma tri_pow {F : Type} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (h : A.BlockTriangular id) (j : ℕ) :
    (A ^ j).BlockTriangular id := by
  induction j with
  | zero => simpa using Matrix.blockTriangular_one
  | succ j ih => rw [pow_succ]; exact ih.mul h

lemma exists_inertia_red_notMem_center (hC : FLc m h Cc) (Ct : Cc < t) (at' : LocalLiftingRing.At t K Q) (dk : Dec Q ≤ Gal K)
    (hr : IsRep (Gal K) ρ) (m2 : 2 ≤ m) (mt : m < t) (hu : u * m ≤ h) (co : u.Coprime m)
    (cr : PadicHodge.D.cris m t K Q ρ)
    (dr : PadicHodge.D.dR m t K Q ρ fun _ => (Multiset.range m).map fun j : ℕ => a + u * j)
    {g₀ : G} (hg₀ : g₀ ∈ Ine Q) (ho : orderOf (modCyclotomicCharacter t g₀) = m) :
    ∃ y ∈ Ine Q, red ρ y ∉ Subgroup.center _ := by
  by_contra! H
  obtain ⟨fd, hQ, tQ⟩ := at'
  have := hQ
  have := nf (⊥ : Fld)
  obtain ⟨φ, hφ⟩ := exists_frob ⊥ Q
  have φK := dk (frob_Dec hφ)
  obtain ⟨Y, hY⟩ := tri m (red ρ φ).val
  obtain ⟨N, fN, hN⟩ := exists_ker fd hr
  have IK : ∀ y ∈ Ine Q, y ∈ Gal K := fun y hy => dk (Ine_le_Dec _ hy)
  have tr : ∀ g ∈ loc K Q, (LocalLiftingRing.cj Y (red ρ) g).val.BlockTriangular id := fun g hg => by
    obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc N bot_le hφ (Gal_bot g) hg.1
    have iK := IK i hi.1
    obtain ⟨nK, n1⟩ := hN n hn
    have e : red ρ (φ ^ j * i * n) = red ρ φ ^ j * red ρ i := by
      rw [hr.1.red _ (mul_mem (pow_mem φK j) iK) _ nK, hr.1.red _ (pow_mem φK j) _ iK, n1, mul_one,
        hr.1.red.pow φK]
    obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 (H i hi.1)
    have e2 : LocalLiftingRing.cj Y (red ρ) (φ ^ j * i * n) = (Y * red ρ φ * Y⁻¹) ^ j * red ρ i := by
      simp only [LocalLiftingRing.cj]
      rw [e, conj_pow]
      have := (Subgroup.mem_center_iff.1 (H i hi.1)) Y⁻¹
      calc Y * (red ρ φ ^ j * red ρ i) * Y⁻¹ = Y * red ρ φ ^ j * (red ρ i * Y⁻¹) := by group
        _ = _ := by rw [← this]; group
    rw [e2, Units.val_mul, Units.val_pow_eq_pow_val, ← hc]
    refine (tri_pow hY j).mul ?_
    exact Matrix.blockTriangular_diagonal _
  obtain ⟨c, -, hcp⟩ := charpoly_red_inertia_eq_X_pow_sub_C hC Ct ⟨fd, hQ, tQ⟩ dk (by omega) hu co cr dr Y tr hg₀ ho
  obtain ⟨s, hs⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 (H g₀ hg₀)
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have tr0 := Matrix.trace_eq_neg_charpoly_coeff (red ρ g₀).val
  have c0 : ((red ρ g₀).val.charpoly).coeff (Fintype.card (Fin m) - 1) = 0 := by
    rw [hcp, Fintype.card_fin, coeff_sub, coeff_X_pow, coeff_C, if_neg (by omega), if_neg (by omega)]
    simp
  have e1 : ((Matrix.scalar (Fin m)) s).trace = (m : kl t) * s := by
    simp [Matrix.scalar_apply, Matrix.trace_diagonal]
  rw [c0, ← hs, e1, neg_zero] at tr0
  have s0 : s ≠ 0 := by
    rintro rfl
    have := (red ρ g₀).det_ne_zero
    rw [← hs] at this
    simp at this
  rcases mul_eq_zero.1 tr0 with e | e
  · have := (CharP.cast_eq_zero_iff (kl t) t m).1 e
    have := Nat.le_of_dvd (by omega) this
    omega
  · exact s0 e

end ha2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2
variable {t m h Cc u : ℕ} [Fact t.Prime] {K N : Fld} {a : ℤ} {ρ : Rep m (Ol t)} {P : Ideal Zb} {s : ℕ}
  {ι : Ql t ≃+* ℂ}

lemma mono_N {M : ℕ} {S : Finset ℕ} (fd : FiniteDimensional ℚ K) (hr : IsRep (Gal K) ρ) (mM : m ≤ M)
    {Y : GL (Fin m) (kl t)} (hY : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red ρ g * Y⁻¹) τ)
    (hI : ∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → ∀ g ∈ Ine Q, LarsenPink.Mono (Y * red ρ g * Y⁻¹) 1)
    (hΩ : ∀ Ω : Fld, FiniteDimensional ℚ Ω → K ≤ Ω → K.relfinrank Ω ≤ M.factorial →
      (∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → Ine P' ⊓ Gal K ≤ Gal Ω) → Ω ≤ N)
    (he : ∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → (t : Zb) ∉ P' → ∃ e' : ℕ, e'.Coprime M.factorial ∧
      ∀ g ∈ Ine P' ⊓ Gal K, red ρ g ^ e' = 1) :
    ∀ g ∈ Gal N, LarsenPink.Mono (Y * red ρ g * Y⁻¹) 1 := by
  have H' : ∀ g, ∃ τ, g ∈ Gal K → LarsenPink.Mono (Y * red ρ g * Y⁻¹) τ := fun g => by
    by_cases b : g ∈ Gal K
    · exact (hY g b).imp fun _ c _ => c
    · exact ⟨1, fun c => absurd c b⟩
  choose τ hτ using H'
  have rm : IsHom (Gal K) fun g => Y * red ρ g * Y⁻¹ := fun b hb c hc => by
    simp only [hr.1.red b hb c hc]; group
  have hom : IsHom (Gal K) τ := fun b hb c hc =>
    LarsenPink.gal_mono_uniq (hτ _ (mul_mem hb hc))
      ((congrArg (LarsenPink.Mono · _) (rm b hb c hc)).mpr (LarsenPink.gal_mono_mul (hτ b hb) (hτ c hc)))
  obtain ⟨N₁, fN₁, hN₁⟩ := exists_ker fd hr
  have hN' : ∀ g ∈ Gal N₁, τ g = 1 := fun g hg => by
    have := hτ g (hN₁ g hg).1
    rw [(hN₁ g hg).2, mul_one, mul_inv_cancel] at this
    exact LarsenPink.gal_mono_uniq this LarsenPink.gal_mono_one
  obtain ⟨Ω, fΩ, le, rk, hΩ'⟩ := LarsenPink.gal_cut fN₁ hom fun g hg => ⟨(hN₁ g hg).1, hN' g hg⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at rk
  have le2 : Ω ≤ N := hΩ Ω fΩ le (rk.trans (Nat.factorial_le mM)) fun P' hP' off g hg => by
    refine (hΩ' g hg.2).2 ?_
    by_cases tP : (t : Zb) ∈ P'
    · exact LarsenPink.gal_mono_uniq (hτ g hg.2) (hI P' hP' tP g hg.1)
    · obtain ⟨e', c, H⟩ := he P' hP' off tP
      have h1 : (Y * red ρ g * Y⁻¹) ^ e' = 1 := by rw [conj_pow, H g hg]; group
      have h2 := LarsenPink.gal_mono_pow (hτ g hg.2) e'
      rw [h1] at h2
      exact ImprimitiveImage.perm_eq_one _ (LarsenPink.gal_mono_uniq h2 LarsenPink.gal_mono_one)
        (Nat.Coprime.coprime_dvd_right (Nat.factorial_dvd_factorial mM) c)
  intro g hg
  have gΩ := Gal_anti le2 hg
  have gK := Gal_anti le gΩ
  have := hτ g gK
  rwa [(hΩ' g gK).1 gΩ] at this

lemma exists_ne_one_and_ne_one_of_isHom {H : Subgroup G} {A B : Type} [Group A] [Group B] {f : G → A} {f' : G → B} (hf : IsHom H f)
    (hf' : IsHom H f') {x y : G} (hx : x ∈ H) (hy : y ∈ H) (h1 : f x ≠ 1) (h2 : f' y ≠ 1) :
    ∃ z ∈ H, f z ≠ 1 ∧ f' z ≠ 1 := by
  by_cases a : f' x = 1
  · by_cases b : f y = 1
    · exact ⟨x * y, mul_mem hx hy, by rwa [hf x hx y hy, b, mul_one], by rwa [hf' x hx y hy, a, one_mul]⟩
    · exact ⟨y, hy, b, h2⟩
  · exact ⟨x, hx, h1, a⟩

lemma side (hC : FLc m h Cc) (Ct : Cc < t) (fd : FiniteDimensional ℚ K) (hm : m.Prime) (m2 : m ≠ 2)
    (mt : m < t) (hu : u * m ≤ h) (co : u.Coprime m) (KN : K ≤ N)
    (dN : ∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → Dec Q ≤ Gal N)
    (hr : IsRep (Gal K) ρ) (him : Im K (red ρ)) (hTy : TyG ι K P ρ s)
    (cd : ∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → PadicHodge.D.cris m t K Q ρ ∧
      PadicHodge.D.dR m t K Q ρ fun _ => (Multiset.range m).map fun j : ℕ => a + u * j)
    (hmono : ∀ Y : GL (Fin m) (kl t), (∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red ρ g * Y⁻¹) τ) →
      (∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → ∀ g ∈ Ine Q, LarsenPink.Mono (Y * red ρ g * Y⁻¹) 1) →
      ∀ g ∈ Gal N, LarsenPink.Mono (Y * red ρ g * Y⁻¹) 1)
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (tQ : (t : Zb) ∈ Q) {g₀ : Gal K} (hg₀ : (g₀ : G) ∈ Ine Q)
    (ho : orderOf (modCyclotomicCharacter t g₀) = m) {ϑ : G → ℂˣ} (T : Tm K P s ϑ) (sc : s.Coprime (GaloisComparison.qq K P))
    (hso : orderOf (GaloisComparison.qq K P : ZMod s) = m) (tI : InT ι K P ρ (charPowerOrbit m (GaloisComparison.qq K P) ϑ))
    (sp : s.Prime) (sl : s ≠ t) (hP : P.IsMaximal)
    {x φ : Gal K} (hx : (x : G) ∈ Ine P) (hx1 : ϑ x ≠ 1) (hφ : IsFrob K P φ) :
    BigImageCase (hom hr.1) ((InertiaClosureOver t).subgroupOf (Gal K)) s (GaloisComparison.qq K P) x φ ∨
      MonomialImageCase (hom hr.1) ((InertiaClosureOver t).subgroupOf (Gal K)) g₀ := by
  have dK : ∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → Dec Q ≤ Gal K := fun Q a b =>
    (dN Q a b).trans (Gal_anti KN)
  have hx' : (x : G) ∈ Ine P ⊓ Gal K := ⟨hx, x.2⟩
  have at' : LocalLiftingRing.At t K Q := ⟨fd, hQ, tQ⟩
  rcases him with B | ⟨ml, hun, Y, hY, hI⟩
  · left
    have big := big_up fd hr hm m2 hTy mt B
    obtain ⟨X, ζ, hζ, hX⟩ := ha.red_conj_diagonal_of_inertial_type tI hm.one_lt.le sp sl.symm hso hx' (T.2.2.1 _ hx') hx1
    obtain ⟨hc', ht⟩ := ha.frob_rel fd hP T sc hφ hx'
    obtain ⟨y, hy, hyc⟩ := exists_inertia_red_notMem_center hC Ct at' (dK Q hQ tQ) hr hm.two_le mt hu co (cd Q hQ tQ).1 (cd Q hQ tQ).2
      hg₀ ho
    have yK := dK Q hQ tQ (Ine_le_Dec _ hy)
    exact ⟨by rw [← MonoidHom.coe_range, hom_range]; exact big, ⟨X, ζ, hζ, hX⟩, ha.red_eq_pow_of_inertial_type tI hc' hx' ht,
      ⟨⟨y, yK⟩, mem_inertiaClosureOver hQ tQ hy, hyc⟩⟩
  · right
    have hN := hmono Y hY hI
    have IN : InertiaClosureOver t ≤ Gal N := inertiaClosureOver_le fun Q a b => (Ine_le_Dec Q).trans (dN Q a b)
    refine ⟨fun c hc d hd => ?_, ?_⟩
    · have e := LarsenPink.gal_diag_comm (hN c (IN hc)) (hN d (IN hd))
      have e2 : Y * (red ρ c * red ρ d) * Y⁻¹ = Y * (red ρ d * red ρ c) * Y⁻¹ := by
        simpa [mul_assoc] using e
      exact mul_left_cancel (mul_right_cancel e2)
    · obtain ⟨c, -, hc⟩ := charpoly_red_inertia_eq_X_pow_sub_C hC Ct at' (dK Q hQ tQ) hm.pos hu co (cd Q hQ tQ).1 (cd Q hQ tQ).2 Y
        (fun g hg i j hij => hN g (dN Q hQ tQ hg.1) i j (by simpa using (ne_of_gt hij))) hg₀ ho
      exact ⟨c, hc⟩

end ha2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2
variable {t m h Cc u : ℕ} {K N : Fld} {a : ℤ} {P : Ideal Zb} {s : ℕ}

lemma half [Fact t.Prime] {ι : Ql t ≃+* ℂ} (hCT : ha.CycTot) (hC : FLc m h Cc) (Ct : Cc < t)
    (fd : FiniteDimensional ℚ K) (hm : m.Prime) (m2 : m ≠ 2)
    (mt : m < t) (hu : u * m ≤ h) (co : u.Coprime m) (KN : K ≤ N)
    (dN : ∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → Dec Q ≤ Gal N) (tm : t ≡ 1 [MOD m])
    (r : Fin 2 → Rep m (Ol t))
    (hi : ∀ i, IsRep (Gal K) (r i) ∧ Im K (red (r i)) ∧ TyG ι K P (r i) s)
    (cd : ∀ i, ∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → PadicHodge.D.cris m t K Q (r i) ∧
      PadicHodge.D.dR m t K Q (r i) fun _ => (Multiset.range m).map fun j : ℕ => a + u * j)
    (hmono : ∀ i, ∀ Y : GL (Fin m) (kl t), (∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red (r i) g * Y⁻¹) τ) →
      (∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → ∀ g ∈ Ine Q, LarsenPink.Mono (Y * red (r i) g * Y⁻¹) 1) →
      ∀ g ∈ Gal N, LarsenPink.Mono (Y * red (r i) g * Y⁻¹) 1) :
    ∃ g ∈ InertiaClosureOver t, (∀ i, ∃ c : kl t, (red (r i) g).val.charpoly = X ^ m - C c) ∧
      orderOf (modCyclotomicCharacter t g) = m := by
  have tp : t.Prime := Fact.out
  have m3 : 3 ≤ m := by have := hm.two_le; omega
  have mo : Odd m := hm.odd_of_ne_two m2
  obtain ⟨Q, hQ, tQ⟩ := AutomorphyLiftingStatement.exists_over tp
  obtain ⟨g₀, hg₀, ho⟩ := ex_g0 hCT tp hQ tQ hm.pos tm
  have dK : ∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → Dec Q ≤ Gal K := fun Q a b =>
    (dN Q a b).trans (Gal_anti KN)
  have g₀K := dK Q hQ tQ (Ine_le_Dec _ hg₀)
  obtain ⟨sp, -, sl, hP, -, ϑ₀, T₀, sc, hso, tI₀⟩ := (hi 0).2.2
  obtain ⟨-, -, -, -, -, ϑ₁, T₁, -, -, tI₁⟩ := (hi 1).2.2
  have := fd
  have := nf K
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob K P
  obtain ⟨x₀, hx₀, hxo₀⟩ := T₀.2.2.2
  obtain ⟨x₁, hx₁, hxo₁⟩ := T₁.2.2.2
  obtain ⟨x, hx, n₀, n₁⟩ := exists_ne_one_and_ne_one_of_isHom T₀.1 T₁.1 hx₀ hx₁
    (fun e => sp.one_lt.ne' (by rw [← hxo₀, e, orderOf_one]))
    (fun e => sp.one_lt.ne' (by rw [← hxo₁, e, orderOf_one]))
  let xg : Gal K := ⟨x, hx.2⟩
  let φg : Gal K := ⟨φ, hφ.1⟩
  let g₀g : Gal K := ⟨g₀, g₀K⟩
  have H0 := side hC Ct fd hm m2 mt hu co KN dN (hi 0).1 (hi 0).2.1 (hi 0).2.2 (cd 0) (hmono 0) hQ tQ
    (g₀ := g₀g) hg₀ ho T₀ sc hso tI₀ sp sl hP (x := xg) (φ := φg) hx.1 n₀ hφ
  have H1 := side hC Ct fd hm m2 mt hu co KN dN (hi 1).1 (hi 1).2.1 (hi 1).2.2 (cd 1) (hmono 1) hQ tQ
    (g₀ := g₀g) hg₀ ho T₁ sc hso tI₁ sp sl hP (x := xg) (φ := φg) hx.1 n₁ hφ
  have hN : ((InertiaClosureOver t).subgroupOf (Gal K)).Normal := (inertiaClosureOver_normal t).subgroupOf _
  obtain ⟨n, hn, hh⟩ := core (ρ := fun i => hom (hi i).1.1) m3 mo sp hso hN
    (fun i => ((hom_range (hi i).1.1) ▸ TensorProductLifting.fin_img fd (hi i).1 : Set.Finite _).to_subtype)
    (Fin.forall_fin_two.2 ⟨H0, H1⟩)
  have nT := Subgroup.commutator_le_left _ _ hn
  have e1 : modCyclotomicCharacter t n = 1 := by
    have : ⁅(InertiaClosureOver t).subgroupOf (Gal K), (InertiaClosureOver t).subgroupOf (Gal K)⁆ ≤ ((modCyclotomicCharacter t).comp (Gal K).subtype).ker :=
      Subgroup.commutator_le.2 fun a _ b _ => by
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
        exact Commute.all _ _
    exact this hn
  refine ⟨(g₀g * n : Gal K), mul_mem (mem_inertiaClosureOver hQ tQ hg₀) nT, fun i => hh i, ?_⟩
  have e2 : modCyclotomicCharacter t ((g₀g * n : Gal K) : G) = modCyclotomicCharacter t g₀ := by
    rw [Subgroup.coe_mul, map_mul, e1, mul_one]
  rw [e2, ho]

lemma residual_trivial_on_inertiaClosureOver {l : ℕ} [Fact l.Prime] {n : ℕ} {ρ : Rep n (Ol l)} (hr : IsRep (Gal K) ρ) (IK : InertiaClosureOver t ≤ Gal K)
    (hU : ∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → Unram K Q ρ) : ∀ g ∈ InertiaClosureOver t, red ρ g = 1 := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨Q, hQ, tQ, hx⟩ := hx
    have := hU Q hQ tQ x ⟨hx, IK (mem_inertiaClosureOver hQ tQ hx)⟩
    simp [red, this]
  | one => exact hr.1.red.one
  | mul x y hx hy ex ey => rw [hr.1.red _ (IK hx) _ (IK hy), ex, ey, one_mul]
  | inv x hx ex => rw [hr.1.red.inv (IK hx), ex, inv_one]

end ha2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha2

lemma ne_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (e : p ≠ q) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (h : (p : Zb) ∈ Q) : (q : Zb) ∉ Q := fun c => e (prime_unique hQ.ne_top hp hq h c)

lemma cheb {t t' m m' b : ℕ} [Fact t.Prime] [Fact t'.Prime] {K N : Fld} (fd : FiniteDimensional ℚ K)
    (fN : FiniteDimensional ℚ N) (gN : GalOver ⊥ N) (KN : K ≤ N) (tt : t ≠ t')
    (r : Fin 2 → Rep m (Ol t)) (r' : Rep m' (Ol t')) (hr : ∀ i, IsRep (Gal K) (r i)) (hr' : IsRep (Gal K) r')
    {g : G} (gN' : g ∈ Gal N) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ (w : Ideal Zb) (q : ℕ) (φ : G), w.IsMaximal ∧ q.Prime ∧ q ∉ B ∧ b < q ∧ (q : Zb) ∈ w ∧ Dec w ≤ Gal N ∧
      IsFrob ⊥ w φ ∧ (q : ZMod t) = (modCyclotomicCharacter t g : ZMod t) ∧ (q : ZMod t') = (modCyclotomicCharacter t' g : ZMod t') ∧
      (∀ i, red (r i) φ = red (r i) g) ∧ red r' φ = red r' g := by
  have tp : t.Prime := Fact.out
  have tp' : t'.Prime := Fact.out
  obtain ⟨N₀, f₀, h₀⟩ := exists_ker fd (hr 0)
  obtain ⟨N₁, f₁, h₁⟩ := exists_ker fd (hr 1)
  obtain ⟨N₂, f₂, h₂⟩ := exists_ker fd hr'
  obtain ⟨L, fL, hL, nL⟩ := @exists_normal (N ⊔ cyc t ⊔ cyc t' ⊔ N₀ ⊔ N₁ ⊔ N₂)
    (fd_sup (fd_sup (fd_sup (fd_sup (fd_sup fN (fd_cyc tp.pos)) (fd_cyc tp'.pos)) f₀) f₁) f₂)
  simp only [sup_le_iff] at hL
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := hL
  let B' := B ∪ {t, t'} ∪ (Finset.range (b + 1)).filter Nat.Prime
  have hB' : ∀ p ∈ B', p.Prime := fun p hp => by
    simp only [B', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hp
    rcases hp with (hp | rfl | rfl) | hp
    exacts [hB p hp, tp, tp', hp.2]
  obtain ⟨w, hw, off, ine, φ, hφ, hg⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ L fL
    ⟨bot_le, fun x _ h hh => nL x h hh⟩ g (Gal_bot g) B' hB'
  have := hw
  obtain ⟨q, qp, qw⟩ := exists_prime_under w
  have qB : q ∉ B' := fun c => off q c qw
  have tw : (t : Zb) ∉ w := off t (by simp [B'])
  have tw' : (t' : Zb) ∉ w := off t' (by simp [B'])
  set c := φ⁻¹ * g with hc
  have eg : φ = g * c⁻¹ := by rw [hc]; group
  have cN := Gal_anti a1 hg
  have φN : φ ∈ Gal N := by rw [eg]; exact mul_mem gN' (inv_mem cN)
  have IL : Ine w ≤ Gal L := fun x hx => ine ⟨hx, Gal_bot x⟩
  have dw := dec_le fN hw (IL.trans (Gal_anti a1)) hφ φN
  have gK := Gal_anti KN gN'
  have key : ∀ {n l : ℕ} [Fact l.Prime] {ρ : Rep n (Ol l)} {N' : Fld}, IsRep (Gal K) ρ →
      (∀ x ∈ Gal N', x ∈ Gal K ∧ red ρ x = 1) → N' ≤ L → red ρ φ = red ρ g := fun hρ hk le => by
    obtain ⟨x1, x2⟩ := hk _ (Gal_anti le hg)
    rw [eg, hρ.1.red _ gK _ (inv_mem x1), hρ.1.red.inv x1, x2, inv_one, mul_one]
  have fr : ∀ {l : ℕ} [Fact l.Prime], cyc l ≤ L → (l : Zb) ∉ w → (q : ZMod l) = (modCyclotomicCharacter l g : ZMod l) :=
    fun le lw => by
    have e1 := modCyclotomicCharacter_frob hw lw hφ
    rw [card_bot qp hw qw] at e1
    have e2 := modCyclotomicCharacter_one (Gal_anti le hg)
    rw [map_mul, map_inv, inv_mul_eq_one] at e2
    rw [← e1, e2]
  refine ⟨w, q, φ, hw, qp, fun c => qB (by simp [B', c]), ?_, qw, dw, hφ, fr a2 tw, fr a3 tw', ?_,
    key hr' h₂ a6⟩
  · by_contra! c
    exact qB (by simp only [B', Finset.mem_union, Finset.mem_filter, Finset.mem_range]; exact .inr ⟨by omega, qp⟩)
  · exact Fin.forall_fin_two.2 ⟨key (hr 0) h₀ a4, key (hr 1) h₁ a5⟩

end ha2

theorem H.elt (hCT : ha.CycTot) (hF : TameTaylorWilesSystems.T.FontaineLaffailleTameWeights) : H.FrobeniusPlaceWithCharpoly := by
  intro m m' h
  obtain ⟨C1, h1⟩ := hF m h
  obtain ⟨C2, h2⟩ := hF m' h
  refine ⟨C1 + C2 + m + m', ?_⟩
  intro t t' b _ _ K N ι ι' S r r' P s s' u u' a a' hm m2 hm' m2' tt Ct Ct' tS tS' KN fN gN dN hΩ he
    tm tm' cu cu' hi hi' um um' B hB
  have fd : FiniteDimensional ℚ K :=
    Module.Finite.of_injective (IntermediateField.inclusion KN).toLinearMap (IntermediateField.inclusion KN).injective
  have tp : t.Prime := Fact.out
  have tp' : t'.Prime := Fact.out
  have mono : ∀ i, ∀ Y : GL (Fin m) (kl t), (∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red (r i) g * Y⁻¹) τ) →
      (∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → ∀ g ∈ Ine Q, LarsenPink.Mono (Y * red (r i) g * Y⁻¹) 1) →
      ∀ g ∈ Gal N, LarsenPink.Mono (Y * red (r i) g * Y⁻¹) 1 := fun i Y hY hI =>
    ha2.mono_N fd (hi i).1 (le_max_left m m') hY hI hΩ fun P' hP' off tP => by
      obtain ⟨e', c, H⟩ := he P' hP' off
      exact ⟨e', c, fun g hg => (H g hg).1 tP i⟩
  have mono' : ∀ _ : Fin 2, ∀ Y : GL (Fin m') (kl t'), (∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red r' g * Y⁻¹) τ) →
      (∀ Q : Ideal Zb, Q.IsMaximal → (t' : Zb) ∈ Q → ∀ g ∈ Ine Q, LarsenPink.Mono (Y * red r' g * Y⁻¹) 1) →
      ∀ g ∈ Gal N, LarsenPink.Mono (Y * red r' g * Y⁻¹) 1 := fun _ Y hY hI =>
    ha2.mono_N fd hi'.1 (le_max_right m m') hY hI hΩ fun P' hP' off tP => by
      obtain ⟨e', c, H⟩ := he P' hP' off
      exact ⟨e', c, fun g hg => (H g hg).2 tP⟩
  obtain ⟨g, gI, gc, go⟩ := ha2.half (N := N) (a := a) (u := u) (P := P) (s := s) (ι := ι) hCT (h := h) h1
    (by omega) fd hm m2 (by omega) um cu KN
    (fun Q a b => dN Q a (.inl b)) tm r (fun i => ⟨(hi i).1, (hi i).2.1, (hi i).2.2.1⟩)
    (fun i Q a b => ((hi i).2.2.2 Q a).2 b) mono
  obtain ⟨g', gI', gc', go'⟩ := ha2.half (N := N) (a := a') (u := u') (P := P) (s := s') (ι := ι') hCT (h := h)
    h2 (by omega) fd hm' m2' (by omega) um' cu' KN
    (fun Q a b => dN Q a (.inr b)) tm' (fun _ => r') (fun _ => ⟨hi'.1, hi'.2.1, hi'.2.2.1⟩)
    (fun _ Q a b => (hi'.2.2.2 Q a).2 b) mono'
  have IN : ∀ {l : ℕ}, (∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Dec Q ≤ Gal N) → ha2.InertiaClosureOver l ≤ Gal N :=
    fun d => ha2.inertiaClosureOver_le fun Q a b => (Ine_le_Dec Q).trans (d Q a b)
  have I1 := IN fun Q a b => dN Q a (.inl b)
  have I2 := IN fun Q a b => dN Q a (.inr b)
  have K1 := I1.trans (Gal_anti KN)
  have K2 := I2.trans (Gal_anti KN)
  have t1 : ∀ i, ∀ x ∈ ha2.InertiaClosureOver t', red (r i) x = 1 := fun i =>
    ha2.residual_trivial_on_inertiaClosureOver (hi i).1 K2 fun Q a b => ((hi i).2.2.2 Q a).1 b
  have t2 : ∀ x ∈ ha2.InertiaClosureOver t, red r' x = 1 :=
    ha2.residual_trivial_on_inertiaClosureOver hi'.1 K1 fun Q a b => (hi'.2.2.2 Q a).1 b
  have e1 : modCyclotomicCharacter t g' = 1 := modCyclotomicCharacter_one (ha2.inertiaClosureOver_le (fun Q a b x hx =>
    ha.x_cyc a (ha2.ne_of_primes tp' tp tt.symm a b) hx) gI')
  have e2 : modCyclotomicCharacter t' g = 1 := modCyclotomicCharacter_one (ha2.inertiaClosureOver_le (fun Q a b x hx =>
    ha.x_cyc a (ha2.ne_of_primes tp tp' tt a b) hx) gI)
  obtain ⟨w, q, φ, hw, qp, qB, bq, qw, dw, hφ, c1, c2, c3, c4⟩ := ha2.cheb (b := b) fd fN gN KN tt r r'
    (fun i => (hi i).1) hi'.1 (g := g * g') (mul_mem (I1 gI) (I2 gI')) B hB
  refine ⟨w, q, φ, hw, qp, qB, bq, qw, dw, hφ, ?_, ?_, fun i _ => ?_, fun _ => ?_⟩
  · rw [c1, map_mul, e1, mul_one, orderOf_units, go]
  · rw [c2, map_mul, e2, one_mul, orderOf_units, go']
  · obtain ⟨c, hc⟩ := gc i
    refine ⟨c, ?_⟩
    rw [c3 i, (hi i).1.1.red _ (K1 gI) _ (K2 gI'), t1 i _ gI', mul_one]
    exact hc
  · obtain ⟨c, hc⟩ := gc' 0
    refine ⟨c, ?_⟩
    rw [c4, hi'.1.1.red _ (K1 gI) _ (K2 gI'), t2 _ gI, one_mul]
    exact hc

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace b4

lemma cheb {t m b : ℕ} [Fact t.Prime] {K N : Fld} (fd : FiniteDimensional ℚ K)
    (fN : FiniteDimensional ℚ N) (KN : K ≤ N)
    (r : Fin 2 → Rep m (Ol t)) (hr : ∀ i, IsRep (Gal K) (r i))
    {g : G} (gN' : g ∈ Gal N) (B : Finset ℕ) :
    ∃ (w : Ideal Zb) (q : ℕ) (φ : G), w.IsMaximal ∧ q.Prime ∧ q ∉ B ∧ b < q ∧ (q : Zb) ∈ w ∧ Dec w ≤ Gal N ∧
      IsFrob ⊥ w φ ∧ (q : ZMod t) = (modCyclotomicCharacter t g : ZMod t) ∧ ∀ i, red (r i) φ = red (r i) g := by
  have tp : t.Prime := Fact.out
  obtain ⟨N₀, f₀, h₀⟩ := exists_ker fd (hr 0)
  obtain ⟨N₁, f₁, h₁⟩ := exists_ker fd (hr 1)
  obtain ⟨L, fL, hL, nL⟩ := @exists_normal (N ⊔ cyc t ⊔ N₀ ⊔ N₁)
    (fd_sup (fd_sup (fd_sup fN (fd_cyc tp.pos)) f₀) f₁)
  simp only [sup_le_iff] at hL
  obtain ⟨⟨⟨a1, a2⟩, a4⟩, a5⟩ := hL
  let B' := B.filter Nat.Prime ∪ {t} ∪ (Finset.range (b + 1)).filter Nat.Prime
  have hB' : ∀ p ∈ B', p.Prime := fun p hp => by
    simp only [B', Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hp
    rcases hp with (hp | rfl) | hp
    exacts [hp.2, tp, hp.2]
  obtain ⟨w, hw, off, ine, φ, hφ, hg⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ L fL
    ⟨bot_le, fun x _ h hh => nL x h hh⟩ g (Gal_bot g) B' hB'
  have := hw
  obtain ⟨q, qp, qw⟩ := exists_prime_under w
  have qB : q ∉ B' := fun c => off q c qw
  have tw : (t : Zb) ∉ w := off t (by simp [B'])
  set c := φ⁻¹ * g with hc
  have eg : φ = g * c⁻¹ := by rw [hc]; group
  have cN := Gal_anti a1 hg
  have φN : φ ∈ Gal N := by rw [eg]; exact mul_mem gN' (inv_mem cN)
  have IL : Ine w ≤ Gal L := fun x hx => ine ⟨hx, Gal_bot x⟩
  have dw := dec_le fN hw (IL.trans (Gal_anti a1)) hφ φN
  have gK := Gal_anti KN gN'
  have key : ∀ {n l : ℕ} [Fact l.Prime] {ρ : Rep n (Ol l)} {N' : Fld}, IsRep (Gal K) ρ →
      (∀ x ∈ Gal N', x ∈ Gal K ∧ red ρ x = 1) → N' ≤ L → red ρ φ = red ρ g := fun hρ hk le => by
    obtain ⟨x1, x2⟩ := hk _ (Gal_anti le hg)
    rw [eg, hρ.1.red _ gK _ (inv_mem x1), hρ.1.red.inv x1, x2, inv_one, mul_one]
  have fr : (q : ZMod t) = (modCyclotomicCharacter t g : ZMod t) := by
    have e1 := modCyclotomicCharacter_frob hw tw hφ
    rw [card_bot qp hw qw] at e1
    have e2 := modCyclotomicCharacter_one (Gal_anti a2 hg)
    rw [map_mul, map_inv, inv_mul_eq_one] at e2
    rw [← e1, e2]
  refine ⟨w, q, φ, hw, qp, fun c => qB (by simp [B', c, qp]), ?_, qw, dw, hφ, fr, ?_⟩
  · by_contra! c
    exact qB (by simp only [B', Finset.mem_union, Finset.mem_filter, Finset.mem_range]; exact .inr ⟨by omega, qp⟩)
  · exact Fin.forall_fin_two.2 ⟨key (hr 0) h₀ a4, key (hr 1) h₁ a5⟩

end b4

theorem B.elt (hCT : ha.CycTot) (hF : TameTaylorWilesSystems.T.FontaineLaffailleTameWeights) : B.AuxiliaryPlaceExists₂ := by
  intro m
  obtain ⟨C1, h1⟩ := hF m m
  refine ⟨C1 + m, ?_⟩
  intro t b _ K N ι S r P s hm m2 Ct tS KN fN gN dN hΩ he tm hi B
  have fd : FiniteDimensional ℚ K :=
    Module.Finite.of_injective (IntermediateField.inclusion KN).toLinearMap (IntermediateField.inclusion KN).injective
  have mono : ∀ i, ∀ Y : GL (Fin m) (kl t), (∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono (Y * red (r i) g * Y⁻¹) τ) →
      (∀ Q : Ideal Zb, Q.IsMaximal → (t : Zb) ∈ Q → ∀ g ∈ Ine Q, LarsenPink.Mono (Y * red (r i) g * Y⁻¹) 1) →
      ∀ g ∈ Gal N, LarsenPink.Mono (Y * red (r i) g * Y⁻¹) 1 := fun i Y hY hI =>
    ha2.mono_N fd (hi i).1 le_rfl hY hI hΩ fun P' hP' off tP => by
      obtain ⟨e', c, H⟩ := he P' hP' off
      exact ⟨e', c, fun g hg => H g hg tP i⟩
  obtain ⟨g, gI, gc, go⟩ := ha2.half (N := N) (a := 0) (u := 1) (P := P) (s := s) (ι := ι) hCT (h := m) h1
    (by omega) fd hm m2 (by omega) (by omega) (Nat.coprime_one_left m) KN dN tm r
    (fun i => ⟨(hi i).1, (hi i).2.1, (hi i).2.2.1⟩)
    (fun i Q a b => by simpa using (hi i).2.2.2 Q a b) mono
  have I1 : ha2.InertiaClosureOver t ≤ Gal N := ha2.inertiaClosureOver_le fun Q a b => (Ine_le_Dec Q).trans (dN Q a b)
  obtain ⟨w, q, φ, hw, qp, qB, bq, qw, dw, hφ, c1, c3⟩ := b4.cheb (b := b) fd fN KN r
    (fun i => (hi i).1) (I1 gI) B
  refine ⟨w, q, φ, hw, qp, qB, bq, qw, dw, hφ, ?_, fun i _ => ?_⟩
  · rw [c1, orderOf_units, go]
  · obtain ⟨c, hc⟩ := gc i
    exact ⟨c, by rw [c3 i]; exact hc⟩

end PolarisedDeformation
end
end
