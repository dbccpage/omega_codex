import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.PhiModules
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
section

open CategoryTheory PadicHodge ProjSpaceCech
universe u
namespace PerfectRingCohomology
noncomputable section
namespace SectionExtension
open AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime] {r : ℕ} (M : MonomialSystem.{u} p r)

theorem ek_self_eq_zero (k : Fin (r + 1)) : ek k k = 0 := sub_self _
theorem mn_eq_mn_of_eq {J : Finset (Fin (r + 1))} {b b' : Fin (r + 1) → ℤ} (hb : b ∈ M0 r J) (hb' : b' ∈ M0 r J)
    (h : b = b') (y : M.G.obj J) : mn M J b hb y = mn M J b' hb' y := by subst h; rfl
theorem exponent_vector_apply_of_ne {k i : Fin (r + 1)} (J : Finset (Fin (r + 1))) (hi : i ≠ k) : tv k J i = if i ∈ J then 1 else 0 := by
  rw [tv, Finset.sum_apply]
  simp [ek, Pi.single_apply, hi]
def IsExtendedSection (c : Ainf p) {j : Fin (r + 1)} (g : M.G.obj {j}) (n : ℕ) (k : Fin (r + 1)) (t : M.G.obj {k}) : Prop :=
  ∀ (J : Finset (Fin (r + 1))) (h1 : k ∈ J) (h2 : j ∈ J), rs M (Finset.singleton_subset_iff.2 h1) t =
    c • mn M J (n • ek k j) (nsmul_mem (coordinateExponent_mem h1 j) n) (rs M (Finset.singleton_subset_iff.2 h2) g)
variable {M}
theorem ex1 {y : Fl p} (hy : nF y < 1) {j : Fin (r + 1)} (g : M.G.obj {j}) (k : Fin (r + 1)) :
    ∃ n t, IsExtendedSection M (tm y) g n k t := by
  by_cases hkj : k = j
  · subst hkj
    refine ⟨0, tm y • g, fun J h1 h2 => ?_⟩
    rw [map_smul, monomialAction_zero _ _ (zero_smul _ _)]
  · have h : ({k} : Finset (Fin (r + 1))) ⊆ {k, j} := by simp
    have h' : ({j} : Finset (Fin (r + 1))) ⊆ {k, j} := by simp
    obtain ⟨n, t, ht⟩ := (M.loc y hy h (Finset.mem_singleton_self k)).1 (rs M h' g)
    have e : rs M h t = tm y • mn M {k, j} (n • ek k j) (nsmul_mem (coordinateExponent_mem (by simp) j) n) (rs M h' g) :=
      ht.trans (congrArg _ (mn_eq_mn_of_eq M _ _ (by rw [tv, Finset.sum_pair hkj, ek_self_eq_zero, zero_add]) _))
    refine ⟨n, t, fun J h1 h2 => ?_⟩
    have hJ : ({k, j} : Finset (Fin (r + 1))) ⊆ J := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    rw [← restrict_restrict_monomialSystem M h hJ, e, map_smul, rs_mn_eq_mn_rs, restrict_restrict_monomialSystem]
theorem isExtendedSection_mono {c : Ainf p} {j k : Fin (r + 1)} {g : M.G.obj {j}} {n n' : ℕ} {t : M.G.obj {k}}
    (h : IsExtendedSection M c g n k t) (hn : n ≤ n') :
    IsExtendedSection M c g n' k (mn M {k} ((n' - n) • ek k j) (nsmul_mem (coordinateExponent_mem (Finset.mem_singleton_self k) j) _) t) := by
  intro J h1 h2
  rw [rs_mn_eq_mn_rs, h J h1 h2, map_smul]
  refine congrArg _ (monomialAction_add M _ _ _ ?_ _).symm
  rw [← add_smul, Nat.sub_add_cancel hn]
theorem exists_isExtendedSection {y : Fl p} (hy : nF y < 1) {j : Fin (r + 1)} (g : M.G.obj {j}) :
    ∃ (n : ℕ) (t : ∀ k, M.G.obj {k}), ∀ k, IsExtendedSection M (tm y) g n k (t k) := by
  choose n t h using ex1 (M := M) hy g
  exact ⟨Finset.univ.sup n, _, fun k => isExtendedSection_mono (h k) (Finset.le_sup (Finset.mem_univ k))⟩
variable (M)
def dd (n : ℕ) (t : ∀ k, M.G.obj {k}) {J : Finset (Fin (r + 1))} {k l : Fin (r + 1)} (hk : k ∈ J) (hl : l ∈ J) :
    M.G.obj J :=
  rs M (Finset.singleton_subset_iff.2 hl) (t l) -
    mn M J (n • ek l k) (nsmul_mem (coordinateExponent_mem hl k) n) (rs M (Finset.singleton_subset_iff.2 hk) (t k))
variable {M}
theorem restrict_sectionDifference_eq_zero {c : Ainf p} {j : Fin (r + 1)} {g : M.G.obj {j}} {n : ℕ} {t : ∀ k, M.G.obj {k}}
    (ht : ∀ k, IsExtendedSection M c g n k (t k)) {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') (hj : j ∈ J') {k l : Fin (r + 1)}
    (hk : k ∈ J) (hl : l ∈ J) : rs M h (dd M n t hk hl) = 0 := by
  rw [dd, map_sub, rs_mn_eq_mn_rs, restrict_restrict_monomialSystem, restrict_restrict_monomialSystem, ht l J' (h hl) hj, ht k J' (h hk) hj, map_smul, sub_eq_zero]
  refine congrArg _ (monomialAction_add M _ _ _ ?_ _)
  simp only [ek]; module
theorem kill_up {J : Finset (Fin (r + 1))} {j k : Fin (r + 1)} (hk : k ∈ J) {m₀ m : ℕ} (hm : m₀ ≤ m) :
    m • ek k j - m₀ • tv k (insert j J) ∈ M0 r J := by
  refine ⟨?_, fun i hi => ?_⟩
  · have e1 := (nsmul_mem (coordinateExponent_mem hk j) m).1
    have e2 := (nsmul_mem (transitionExponent_mem (J := J) hk (insert j J)) m₀).1
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, e1, e2, sub_self]
  · have hik : i ≠ k := fun e => hi (e ▸ hk)
    have e : (m • ek k j - m₀ • tv k (insert j J)) i = m * ek k j i - m₀ * tv k (insert j J) i := by simp
    have e2 : ek k j i = if i = j then 1 else 0 := by simp [ek, Pi.single_apply, hik]
    have hm' : (m₀ : ℤ) ≤ m := by exact_mod_cast hm
    rw [e, e2, exponent_vector_apply_of_ne _ hik]
    simp only [Finset.mem_insert, hi, or_false]
    by_cases hij : i = j
    · rw [if_pos hij]; linarith
    · simp [hij]
theorem exists_eventually_tm_smul_mn_dd_eq_zero {c : Ainf p} {j : Fin (r + 1)} {g : M.G.obj {j}} {n : ℕ} {t : ∀ k, M.G.obj {k}}
    (ht : ∀ k, IsExtendedSection M c g n k (t k)) {z : Fl p} (hz : nF z < 1) {J : Finset (Fin (r + 1))} {k l : Fin (r + 1)}
    (hk : k ∈ J) (hl : l ∈ J) : ∃ m₀ : ℕ, ∀ m ≥ m₀,
      tm z • mn M J (m • ek k j) (nsmul_mem (coordinateExponent_mem hk j) m) (dd M n t hk hl) = 0 := by
  have h : J ⊆ insert j J := Finset.subset_insert j J
  obtain ⟨m₀, e⟩ := (M.loc z hz h hk).2 _ (restrict_sectionDifference_eq_zero ht h (Finset.mem_insert_self j J) hk hl)
  refine ⟨m₀, fun m hm => ?_⟩
  have e' : tm z • mn M J (m₀ • tv k (insert j J)) (nsmul_mem (transitionExponent_mem hk _) m₀) (dd M n t hk hl) = 0 := e
  rw [monomialAction_add M (kill_up hk hm) (nsmul_mem (transitionExponent_mem hk _) m₀) _ (sub_add_cancel _ _).symm, ← map_smul, e', map_zero]
theorem tm_smul_mn_dd_eq_zero_forall {c : Ainf p} {j : Fin (r + 1)} {g : M.G.obj {j}} {n : ℕ} {t : ∀ k, M.G.obj {k}}
    (ht : ∀ k, IsExtendedSection M c g n k (t k)) {z : Fl p} (hz : nF z < 1) : ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ (J : Finset (Fin (r + 1))) (k l : Fin (r + 1)) (hk : k ∈ J) (hl : l ∈ J),
        tm z • mn M J (m • ek k j) (nsmul_mem (coordinateExponent_mem hk j) m) (dd M n t hk hl) = 0 := by
  have h : ∀ q : Finset (Fin (r + 1)) × Fin (r + 1) × Fin (r + 1), ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ (hk : q.2.1 ∈ q.1) (hl : q.2.2 ∈ q.1),
        tm z • mn M q.1 (m • ek q.2.1 j) (nsmul_mem (coordinateExponent_mem hk j) m) (dd M n t hk hl) = 0 := by
    rintro ⟨J, k, l⟩
    by_cases hk : k ∈ J
    · by_cases hl : l ∈ J
      · obtain ⟨m₀, e⟩ := exists_eventually_tm_smul_mn_dd_eq_zero ht hz hk hl
        exact ⟨m₀, fun m hm _ _ => e m hm⟩
      · exact ⟨0, fun _ _ _ h => absurd h hl⟩
    · exact ⟨0, fun _ _ h => absurd h hk⟩
  choose f hf using h
  exact ⟨Finset.univ.sup f, fun m hm J k l hk hl =>
    hf (J, k, l) m ((Finset.le_sup (Finset.mem_univ _)).trans hm) hk hl⟩
theorem corrected_sections_cocycle {j : Fin (r + 1)} {n m : ℕ} {t : ∀ k, M.G.obj {k}} {c : Ainf p}
    (hd : ∀ (J : Finset (Fin (r + 1))) (k l : Fin (r + 1)) (hk : k ∈ J) (hl : l ∈ J),
      c • mn M J (m • ek k j) (nsmul_mem (coordinateExponent_mem hk j) m) (dd M n t hk hl) = 0) :
    Coc M (n + m) fun k =>
      c • mn M {k} (m • ek k j) (nsmul_mem (coordinateExponent_mem (Finset.mem_singleton_self k) j) m) (t k) := by
  intro J k l hk hl
  have hb := nsmul_mem (coordinateExponent_mem hl j) m
  have h1 : rs M (Finset.singleton_subset_iff.2 hl) (t l) = dd M n t hk hl +
      mn M J (n • ek l k) (nsmul_mem (coordinateExponent_mem hl k) n) (rs M (Finset.singleton_subset_iff.2 hk) (t k)) :=
    (sub_add_cancel _ _).symm
  have h2 : c • mn M J (m • ek l j) hb (dd M n t hk hl) = 0 := by
    rw [monomialAction_add M (nsmul_mem (coordinateExponent_mem hl k) m) (nsmul_mem (coordinateExponent_mem hk j) m) hb (by simp only [ek]; module),
      ← map_smul, hd J k l hk hl, map_zero]
  simp only [map_smul, rs_mn_eq_mn_rs]
  rw [h1, map_add, smul_add, h2, zero_add]
  refine congrArg _ ?_
  rw [← monomialAction_add M (nsmul_mem (coordinateExponent_mem hl j) m) (nsmul_mem (coordinateExponent_mem hl k) n)
      (add_mem hb (nsmul_mem (coordinateExponent_mem hl k) n)) rfl,
    ← monomialAction_add M (nsmul_mem (coordinateExponent_mem hl k) (n + m)) (nsmul_mem (coordinateExponent_mem hk j) m)
      (add_mem hb (nsmul_mem (coordinateExponent_mem hl k) n)) (by simp only [ek]; module)]
end SectionExtension
theorem sectionExtension_holds (p : ℕ) [Fact p.Prime] : T.Ext.{u} p := by
  intro r M x hx j g
  obtain ⟨y, z, hy, hz, rfl⟩ := PhiModuleAlgebra.split2 hx
  obtain ⟨n, t, ht⟩ := SectionExtension.exists_isExtendedSection (M := M) hy g
  obtain ⟨m₀, hm⟩ := SectionExtension.tm_smul_mn_dd_eq_zero_forall ht hz
  refine ⟨n + m₀ + 1, fun N hN => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = n + m := ⟨N - n, by omega⟩
  have hs := SectionExtension.corrected_sections_cocycle (hm m (by omega))
  refine ⟨SectionExtension.hom (by omega) hs, ?_⟩
  rw [SectionExtension.hom_single_generator]
  have e := ht j {j} (Finset.mem_singleton_self j) (Finset.mem_singleton_self j)
  rw [SectionExtension.restrict_self_monomialSystem, SectionExtension.restrict_self_monomialSystem, SectionExtension.monomialAction_zero _ _ (by rw [SectionExtension.ek_self_eq_zero, smul_zero])] at e
  have e' : tm (y * z) = tm z * tm y := by rw [mul_comm y z]; exact map_mul (WittVector.teichmuller p) z y
  rw [SectionExtension.monomialAction_zero _ _ (by rw [SectionExtension.ek_self_eq_zero, smul_zero]), e, smul_smul, e']
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge
open scoped TensorProduct
universe u
namespace PerfectRingCohomology
noncomputable section
namespace AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime] {r : ℕ}
theorem MonomialSystem.Loc.mul {M : MonomialSystem.{u} p r} {x : Fl p} {j : Fin (r + 1)} (h : M.Loc x j) (z : Fl p) : M.Loc (x * z) j := by
  obtain ⟨L, hL, F, _, _, hF, u, h1, h2, h3, h4⟩ := h
  refine ⟨L, hL, F, _, _, hF, u, h1, h2, fun m => ?_, fun n y b hb => ?_⟩
  · rw [tiltTeichmuller_mul, mul_comm, mul_smul]; exact Submodule.smul_mem _ _ (h3 m)
  · have := h4 n y (fun i => tm z * b i) (by
      simp only [mul_smul, ← Finset.smul_sum, hb, smul_zero])
    simpa only [tiltTeichmuller_mul, mul_assoc] using this
theorem root (k : ℕ) {y : Fl p} (hy : nF y < 1) : ∃ x : Fl p, nF x < 1 ∧ ∃ c : Ainf p, tm y = tm x ^ k * c := by
  obtain ⟨x, hx, c, hc⟩ := exists_root (R := Ainf p) k y hy
  exact ⟨x, hx, c, hc⟩
theorem cech_sub {R : Type} [CommRing R] (G : Finset (Fin (r + 1)) ⥤ ModuleCat.{u} R) {q : ℕ} (hq : r < q) :
    Subsingleton ((orderedCech G).H q) := by
  have : IsEmpty {s : Fin (q + 1) → Fin (r + 1) // StrictMono s} :=
    ⟨fun s => by have := Fintype.card_le_of_injective s.1 s.2.injective; simp at this; omega⟩
  have hX : Subsingleton ((orderedCech G).X q) := ⟨fun a b => funext fun s => (IsEmpty.false s).elim⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := (orderedCech G).cl_surj q a
  obtain ⟨b, rfl⟩ := (orderedCech G).cl_surj q b
  exact congrArg _ (Subtype.ext (hX.elim _ _))
theorem isAlmostFinitelyGenerated_of_subsingleton {N : Type*} [AddCommGroup N] [Module (Ainf p) N] [Subsingleton N] : IsAlmostFinitelyGenerated p (Ainf p) N :=
  fun _ _ => ⟨⊥, Submodule.fg_bot, fun y => by rw [Subsingleton.elim (_ • y) 0]; exact Submodule.zero_mem _⟩
end AlmostQuasiCoherent
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge
open scoped TensorProduct
universe u
namespace PerfectRingCohomology
noncomputable section
namespace AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {M : MonomialSystem.{u} p r}
def cpr (n : ℕ) (i : Fin n) : (Fin n → AinfModPTeichmuller p) →ₗ[Ainf p] (Fin 1 → AinfModPTeichmuller p) :=
  LinearMap.pi fun _ => LinearMap.proj i
def epr (n : ℕ) (d : ℤ) (J : Finset (Fin (r + 1))) (i : Fin n) :
    (TwistedMonomialFunctor (p := p) r n d).obj J →ₗ[Ainf p] (TwistedMonomialFunctor (p := p) r 1 d).obj J :=
  Finsupp.mapRange.linearMap (cpr n i)
theorem twistProj_map (n : ℕ) (d : ℤ) {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') (i : Fin n) (e) :
    epr n d J' i ((TwistedMonomialFunctor (p := p) r n d).map (homOfLE h) e) = (TwistedMonomialFunctor r 1 d).map (homOfLE h) (epr n d J i e) :=
  (Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _)).symm
theorem twistProj_shift (n : ℕ) (d : ℤ) (J : Finset (Fin (r + 1))) (i : Fin n) (b) (hb : b ∈ M0 r J) (e) :
    epr n d J i (sh (p := p) n d b hb e) = sh 1 d b hb (epr n d J i e) :=
  (Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _)).symm
def HomE.sum {n : ℕ} {d : ℤ} (φ : Fin n → M.TwistModPHom 1 d) : M.TwistModPHom n d where
  φ J := ∑ i, (φ i).φ J ∘ₗ epr n d J i
  nat h e := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.comp_apply, LinearMap.comp_apply, (φ i).nat, twistProj_map]
  mon J b hb e := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.comp_apply, LinearMap.comp_apply, twistProj_shift, (φ i).mon]
theorem HomE.sum_single {n : ℕ} {d : ℤ} (φ : Fin n → M.TwistModPHom 1 d) (J : Finset (Fin (r + 1)))
    (a : ProjSpaceCech.Twist.Mon r d J) (i : Fin n) :
    (HomE.sum φ).φ J (Finsupp.single a (Pi.single i 1)) = (φ i).φ J (Finsupp.single a 1) := by
  show (∑ k, (φ k).φ J ∘ₗ epr n d J k) _ = _
  erw [LinearMap.sum_apply]
  rw [Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => (h (Finset.mem_univ _)).elim)]
  · erw [LinearMap.comp_apply]
    congr 1
    refine (Finsupp.mapRange_single (hf := map_zero (cpr n i))).trans ?_
    congr 1; funext _; simp [cpr]
  · erw [LinearMap.comp_apply]
    have h0 : epr (p := p) n d J k (Finsupp.single a (Pi.single i 1)) = 0 := by
      refine (Finsupp.mapRange_single (hf := map_zero (cpr n k))).trans ?_
      rw [show cpr n k (Pi.single i 1) = 0 from funext fun _ => by simp [cpr, Pi.single_apply, hk]]
      exact Finsupp.single_zero a
    rw [h0, map_zero]
end AlmostQuasiCoherent
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge
open scoped TensorProduct
universe u
namespace PerfectRingCohomology
noncomputable section
namespace AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {M : MonomialSystem.{u} p r}
theorem loc_gen {x : Fl p} {j : Fin (r + 1)} (h : M.Loc x j) : ∃ (m : ℕ) (g : Fin m → M.G.obj {j}),
    ∀ S : Submodule (Ainf p) (M.G.obj {j}), (∀ b (hb : b ∈ M0 r {j}), ∀ y ∈ S, M.mon {j} (mo b hb) y ∈ S) →
      (∀ l, g l ∈ S) → ∀ z, tm x • z ∈ S := by
  obtain ⟨L, _, F, _, _, hF, u, h1, h2, h3, -⟩ := h
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin (r + 1)) (IntegerSubring p L)) (M := F)
  refine ⟨m, fun l => u (f l), fun S hS hg z => ?_⟩
  have hP : ∀ (P : MvPolynomial (Fin (r + 1)) (IntegerSubring p L)) (w : F), u w ∈ S → u (P • w) ∈ S := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C s =>
      intro w hw
      obtain ⟨b, hb⟩ := θ_surj (p := p) s
      rw [h2 s b w hb]; exact S.smul_mem b hw
    | add P Q hP hQ => intro w hw; rw [add_smul, map_add]; exact S.add_mem (hP w hw) (hQ w hw)
    | mul_X P k hP =>
      intro w hw
      rw [mul_comm, mul_smul, h1]
      exact hS _ _ _ (hP w hw)
  have hu : ∀ w : F, u w ∈ S := by
    intro w
    have hw : w ∈ Submodule.span (MvPolynomial (Fin (r + 1)) (IntegerSubring p L)) (Set.range f) := by
      rw [hf]; exact Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw; exact hg l
    | zero => rw [map_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul P w _ hw => exact hP P w hw
  have : tm x • z ∈ Submodule.span (Ainf p) (Set.range u) := h3 z
  exact (Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact hu w)) this
theorem transitionExponent_eq_zero {J : Finset (Fin (r + 1))} {j : Fin (r + 1)} (hj : j ∈ J) {l : Fin (r + 1)} (hl : l ∉ J) :
    tv j J l = 0 := by
  rw [tv, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have h1 : l ≠ k := fun e => hl (e ▸ hk)
  have h2 : l ≠ j := fun e => hl (e ▸ hj)
  simp [ek, Pi.single_apply, h1, h2]
theorem neg_transitionExponent_mem {J : Finset (Fin (r + 1))} {j : Fin (r + 1)} (hj : j ∈ J) (k : ℕ) : -(k • tv j J) ∈ M0 r J := by
  refine ⟨?_, fun l hl => ?_⟩
  · simp only [Pi.neg_apply, Pi.smul_apply, Finset.sum_neg_distrib, ← Finset.smul_sum, (transitionExponent_mem hj J).1,
      smul_zero, neg_zero]
  · simp [transitionExponent_eq_zero hj hl]
theorem mon_neg (M : MonomialSystem.{u} p r) {J : Finset (Fin (r + 1))} {b : Fin (r + 1) → ℤ} (hb : b ∈ M0 r J)
    (hb' : -b ∈ M0 r J) (w : M.G.obj J) : M.mon J (mo (-b) hb') (M.mon J (mo b hb) w) = w := by
  rw [← Module.End.mul_apply, ← map_mul]
  have : mo (-b) hb' * mo b hb = 1 := by
    change Multiplicative.ofAdd (⟨-b, hb'⟩ + ⟨b, hb⟩ : M0 r J) = Multiplicative.ofAdd 0
    congr 1; exact Subtype.ext (neg_add_cancel b)
  rw [this, map_one]; rfl
theorem gen_image (hE : T.Ext.{u} p) (M : MonomialSystem.{u} p r) {x : Fl p} (hx : nF x < 1) (hL : ∀ j, M.Loc x j) :
    ∃ (n N : ℕ) (φ : M.TwistModPHom n (-(N : ℤ))), ∀ J, J.Nonempty → ∀ z : M.G.obj J,
      tm x ^ 3 • z ∈ LinearMap.range (φ.φ J) := by
  classical
  choose m g hg using fun j => loc_gen (hL j)
  choose N₀ hN₀ using fun (jl : Σ j, Fin (m j)) => hE r M x hx jl.1 (g jl.1 jl.2)
  let N := Finset.univ.sup N₀
  choose φs hφs using fun jl => hN₀ jl N (Finset.le_sup (Finset.mem_univ jl))
  let e := Fintype.equivFin (Σ j, Fin (m j))
  let φ : M.TwistModPHom _ (-(N : ℤ)) := HomE.sum fun i => φs (e.symm i)
  have hmon : ∀ J b (hb : b ∈ M0 r J), ∀ y ∈ LinearMap.range (φ.φ J), M.mon J (mo b hb) y ∈ LinearMap.range (φ.φ J) := by
    rintro J b hb _ ⟨w, rfl⟩; exact ⟨_, φ.mon J b hb w⟩
  have comp_eq_chart : ∀ j (z : M.G.obj {j}), tm x • tm x • z ∈ LinearMap.range (φ.φ {j}) := by
    intro j z
    let S := (LinearMap.range (φ.φ {j})).comap ((tm x : Ainf p) • LinearMap.id)
    refine hg j S (fun b hb y hy => ?_) (fun l => ?_) z
    · have hy' : (tm x : Ainf p) • y ∈ LinearMap.range (φ.φ {j}) := hy
      show ((tm x : Ainf p) • LinearMap.id) (M.mon {j} (mo b hb) y) ∈ LinearMap.range (φ.φ {j})
      rw [LinearMap.smul_apply, LinearMap.id_apply, ← map_smul]; exact hmon _ _ _ _ hy'
    · show ((tm x : Ainf p) • LinearMap.id) (g j l) ∈ LinearMap.range (φ.φ {j})
      rw [LinearMap.smul_apply, LinearMap.id_apply]
      refine ⟨Finsupp.single (yj j N) (Pi.single (e ⟨j, l⟩) 1), ?_⟩
      rw [HomE.sum_single]
      simp only [Equiv.symm_apply_apply]
      exact hφs ⟨j, l⟩
  refine ⟨_, N, φ, fun J ⟨j, hj⟩ z => ?_⟩
  obtain ⟨k, y, hy⟩ := (M.loc x hx (Finset.singleton_subset_iff.2 hj) (Finset.mem_singleton_self j)).1 z
  obtain ⟨w, hw⟩ := comp_eq_chart j y
  have h1 : tm x ^ 3 • M.mon J (mo (k • tv j J) (nsmul_mem (transitionExponent_mem (Finset.singleton_subset_iff.2 hj (Finset.mem_singleton_self j)) J) k)) z ∈ LinearMap.range (φ.φ J) := by
    refine ⟨(TwistedMonomialFunctor r _ _).map (homOfLE (Finset.singleton_subset_iff.2 hj)) w, ?_⟩
    rw [← φ.nat, hw, map_smul, map_smul, hy, smul_smul, smul_smul, pow_succ, pow_two]
  have h2 := hmon J _ (neg_transitionExponent_mem hj k) _ h1
  rwa [map_smul, mon_neg] at h2
end AlmostQuasiCoherent
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge Function
universe u
namespace PerfectRingCohomology
noncomputable section
namespace AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {M : MonomialSystem.{u} p r} {n : ℕ} {d : ℤ}
def MonomialSystem.TwistModPHom.qF (φ : M.TwistModPHom n d) : Finset (Fin (r + 1)) ⥤ ModuleCat.{0} (Ainf p) where
  obj J := ModuleCat.of (Ainf p) ((TwistedMonomialFunctor (p := p) r n d).obj J ⧸ LinearMap.ker (φ.φ J))
  map {J J'} h := ModuleCat.ofHom (Submodule.mapQ _ _ ((TwistedMonomialFunctor r n d).map h).hom fun e he => by
    rw [Submodule.mem_comap, LinearMap.mem_ker] at *
    have := φ.nat h.le e
    rw [he, map_zero] at this
    exact this.symm)
  map_id J := by
    ext1; refine Submodule.linearMap_qext _ (LinearMap.ext fun e => ?_)
    change Submodule.Quotient.mk ((TwistedMonomialFunctor r n d).map (𝟙 J) e) = Submodule.Quotient.mk e
    rw [(TwistedMonomialFunctor r n d).map_id]; rfl
  map_comp h h' := by
    ext1; refine Submodule.linearMap_qext _ (LinearMap.ext fun e => ?_)
    change Submodule.Quotient.mk ((TwistedMonomialFunctor r n d).map (h ≫ h') e) = Submodule.Quotient.mk ((TwistedMonomialFunctor r n d).map h' ((TwistedMonomialFunctor r n d).map h e))
    rw [(TwistedMonomialFunctor r n d).map_comp]; rfl
variable (φ : M.TwistModPHom n d)
def cf1 : Cx.Hom (RingHom.id (Ainf p)) (orderedCech φ.kernelFunctor) (orderedCech (TwistedMonomialFunctor (p := p) r n d)) :=
  cechMap _ _ _ (fun J => (LinearMap.ker (φ.φ J)).subtype) fun _ _ => rfl
def cg1 : Cx.Hom (RingHom.id (Ainf p)) (orderedCech (TwistedMonomialFunctor (p := p) r n d)) (orderedCech φ.qF) :=
  cechMap _ _ _ (fun J => (LinearMap.ker (φ.φ J)).mkQ) fun _ _ => rfl
def cechQuotientKerMap : Cx.Hom (RingHom.id (Ainf p)) (orderedCech φ.qF) (orderedCech M.G) :=
  cechMap _ _ _ (fun J => (LinearMap.ker (φ.φ J)).liftQ (φ.φ J) le_rfl) fun a x => by
    obtain ⟨e, rfl⟩ := Submodule.mkQ_surjective _ x
    exact (φ.nat a.le e).symm
theorem shortExact_cech_kernel : Cx.ComplexShortExact (cf1 φ) (cg1 φ) where
  inj q (x : (orderedCech φ.kernelFunctor).X q) y h := funext fun s => Subtype.ext (congrFun h s)
  ex q (y : (orderedCech (TwistedMonomialFunctor (p := p) r n d)).X q) := by
    refine ⟨fun h => ⟨fun s => ⟨y s, ?_⟩, rfl⟩, ?_⟩
    · have := congrFun h s
      exact (Submodule.Quotient.mk_eq_zero _).1 this
    · rintro ⟨x, rfl⟩
      exact funext fun s => (Submodule.Quotient.mk_eq_zero _).2 (x s).2
  surj q (y : (orderedCech φ.qF).X q) := ⟨fun s => (Submodule.mkQ_surjective _ (y s)).choose,
    funext fun s => (Submodule.mkQ_surjective _ (y s)).choose_spec⟩
end AlmostQuasiCoherent
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge Function
universe u v
namespace PerfectRingCohomology
noncomputable section
namespace AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {M : MonomialSystem.{u} p r} {n : ℕ} {d : ℤ}
theorem cohomology_smul_eq_zero_of_cochains {R : Type} [CommRing R] (K : Cx.{v} R) (c : R) (h : ∀ q (y : K.X q), c • y = 0) (q : ℕ)
    (w : K.H q) : c • w = 0 := by
  obtain ⟨z, rfl⟩ := K.cl_surj q w
  rw [← map_smul]
  exact (K.cl_eq_zero _).2 (by rw [Submodule.coe_smul, h]; exact zero_mem _)
theorem ker_kill (φ : M.TwistModPHom n d) (c : Ainf p) (hc : c ∈ Ideal.span {(p : Ainf p), tm (pb p)}) (q : ℕ)
    (y : (orderedCech φ.kernelFunctor).X q) : c • y = 0 :=
  funext fun s => Subtype.ext (twistModP_smul_eq_zero n d _ c hc (y s).1)
theorem exists_tilt_eq_pow_mul (k : ℕ) {x : Fl p} (hx : nF x < 1) : ∃ z w : Fl p, nF z < 1 ∧ x = z ^ k * w := by
  obtain ⟨z, rfl⟩ := (iterateFrobeniusEquiv (Fl p) p k).surjective x
  rw [iterateFrobeniusEquiv_def] at hx ⊢
  refine ⟨z, z ^ (p ^ k - k), ?_, ?_⟩
  · by_contra e
    simp only [nF, map_pow, SubmonoidClass.coe_pow, norm_pow, not_lt] at hx e
    exact (one_le_pow₀ e).not_gt hx
  · rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le]
theorem cechQuotientKerMap_almost_surjective (φ : M.TwistModPHom n d) {x : Fl p}
    (hφ : ∀ J : Finset (Fin (r + 1)), J.Nonempty → ∀ z : M.G.obj J, tm x ^ 3 • z ∈ LinearMap.range (φ.φ J))
    (q : ℕ) (w : (orderedCech M.G).H q) : ∃ v, (cechQuotientKerMap φ).H q v = tm x ^ 3 • w := by
  obtain ⟨z, rfl⟩ := (orderedCech M.G).cl_surj q w
  have hne : ∀ s : {s : Fin (q + 1) → Fin (r + 1) // StrictMono s}, (Finset.univ.image s.1).Nonempty :=
    fun s => ⟨s.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  choose e he using fun s => hφ _ (hne s) (z.1 s)
  let c : (orderedCech φ.qF).X q := fun s => Submodule.mkQ _ (e s)
  have hc : (cechQuotientKerMap φ).f q c = tm x ^ 3 • z.1 := funext fun s => he s
  have hinjJ : ∀ J, Injective ((LinearMap.ker (φ.φ J)).liftQ (φ.φ J) le_rfl) := fun J =>
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have hinj : Injective ((cechQuotientKerMap φ).f (q + 1)) := fun a b h => funext fun s => hinjJ _ (congrFun h s)
  have hdc : (orderedCech φ.qF).d q c = 0 := hinj (by
    rw [(cechQuotientKerMap φ).comm, hc, map_smul, show (orderedCech M.G).d q z.1 = 0 from z.2, smul_zero, map_zero])
  refine ⟨(orderedCech φ.qF).cl q ⟨c, hdc⟩, ?_⟩
  rw [Cx.Hom.H_cl, ← map_smul]
  exact congrArg _ (Subtype.ext hc)
end AlmostQuasiCoherent
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge Function
universe u
namespace PerfectRingCohomology
noncomputable section
namespace AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime] {r : ℕ}
theorem step (hE : T.Ext.{u} p) (hK : T.KernelAlmostFinite.{u} p) (hOL : T.IntegerRingApproximation p) (M : MonomialSystem.{u} p r)
    (hM : ∀ x, nF x < 1 → ∀ j, M.Loc x j) (q : ℕ)
    (IH : ∀ K : MonomialSystem.{0} p r, (∀ x, nF x < 1 → ∀ j, K.Loc x j) → IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech K.G).H (q + 1))) :
    IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech M.G).H q) := by
  intro y hy
  obtain ⟨x, w, hx, rfl⟩ := exists_tilt_eq_pow_mul 4 hy
  obtain ⟨n, N, φ, hφ⟩ := gen_image hE M hx (hM x hx)
  obtain ⟨hL, k, hkL⟩ := hK hOL r M n _ φ
  have hKL : ∀ x', nF x' < 1 → ∀ j, (kernelMonomialSystem φ hL).Loc x' j := by
    intro x' hx' j
    obtain ⟨z, w', hz, rfl⟩ := exists_tilt_eq_pow_mul (k + 1) hx'
    exact (hkL z hz (hM z hz) j).mul w'
  have h1 : IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech φ.kernelFunctor).H (q + 1)) := IH (kernelMonomialSystem φ hL) hKL
  have hp : ∀ c ∈ Ideal.span {(p : Ainf p), tm (pb p)}, ∀ y : (orderedCech φ.kernelFunctor).H (q + 1), c • y = 0 :=
    fun c hc y => cohomology_smul_eq_zero_of_cochains _ _ (ker_kill φ c hc) _ y
  have h2 : IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech φ.qF).H q) :=
    PhiModuleAlgebra.serreExt _ _ _ ((cg1 φ).H q) ((shortExact_cech_kernel φ).δ q) (hp _ (Ideal.subset_span (by simp)))
      ⟨1, fun y => by rw [pow_one]; exact hp _ (Ideal.subset_span (by simp)) y⟩
      (fun x' _ z hz => by
        obtain ⟨y', hy'⟩ := ((shortExact_cech_kernel φ).ex₃ q z).1 hz
        exact ⟨tm x' • y', by rw [map_smul, hy']⟩)
      (isAlmostFinitelyGenerated_cechO_ET r n _ q) h1
  obtain ⟨N₁, hN₁, hN₁'⟩ := h2 x hx
  refine ⟨N₁.map ((cechQuotientKerMap φ).H q), hN₁.map _, fun v => ?_⟩
  obtain ⟨v', hv'⟩ := cechQuotientKerMap_almost_surjective φ hφ q v
  have e : algebraMap (Ainf p) (Ainf p) (tm (x ^ 4 * w)) • v = tm w • (cechQuotientKerMap φ).H q (tm x • v') := by
    rw [map_smul, hv', smul_smul, smul_smul, Algebra.algebraMap_self, RingHom.id_apply, tiltTeichmuller_mul, tiltTeichmuller_pow]
    congr 1; ring
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_)
  have := hN₁' v'
  rwa [Algebra.algebraMap_self, RingHom.id_apply] at this
theorem monomial_system_almost_finite (hE0 : T.Ext.{0} p) (hK0 : T.KernelAlmostFinite.{0} p) (hE : T.Ext.{u} p) (hK : T.KernelAlmostFinite.{u} p)
    (hOL : T.IntegerRingApproximation p) : T.MonomialSystemAlmostFinite.{u} p := by
  intro r M hM q
  have P0 : ∀ k q, r + 1 - q ≤ k → ∀ K : MonomialSystem.{0} p r, (∀ x, nF x < 1 → ∀ j, K.Loc x j) →
      IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech K.G).H q) := by
    intro k
    induction k with
    | zero =>
      intro q hq K _
      have := cech_sub K.G (show r < q by omega)
      exact isAlmostFinitelyGenerated_of_subsingleton
    | succ k ih =>
      intro q hq K hK'
      by_cases hrq : r < q
      · have := cech_sub K.G hrq
        exact isAlmostFinitelyGenerated_of_subsingleton
      · exact step hE0 hK0 hOL K hK' q (ih (q + 1) (by omega))
  exact step hE hK hOL M hM q (P0 _ (q + 1) le_rfl)
end AlmostQuasiCoherent
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge
universe u
namespace PerfectRingCohomology
noncomputable section
namespace AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime]
theorem almostFin_of (hK0 : T.KernelAlmostFinite.{0} p) (hK : T.KernelAlmostFinite.{u} p) : T.AlmostFin.{u} p := by
  intro hOL R₀ _ ι X f r P Q hQ q
  obtain ⟨M, hMG, hML⟩ := T.chart_system_is_monomial (p := p) ι P Q
  have := monomial_system_almost_finite (sectionExtension_holds p) hK0 (sectionExtension_holds p) hK hOL r M (fun x hx j => hML x hx j (hQ x hx j)) q
  rwa [hMG] at this
end AlmostQuasiCoherent
end
end PerfectRingCohomology
end
