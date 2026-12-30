import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.IndependentCycles

noncomputable section
namespace ArtinSoluble.C.Mix
open Iwasawa System Expansion PowerSeries Lines
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}

theorem Test.le {n} {Q : Fin n → Marked p} (h : Test K S T Q) : S ⊆ T := Set.subset_union_left.trans h.subset

structure Nondeg {R : Type} [CommRing R] (f : Iwasawa W (Cl K.toSubgroup S) →+* R) : Prop where
  one : ∀ w ∈ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ IsUnit (f (1 - of W (toCl _ S g)))
  dual : ∀ w ∈ pPlaces p, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ IsUnit (f (algebraMap W _ (algebraMap ℤ_[p] W (eps p g)) - of W (toCl _ S g)))
  rich : ∃ g : K.toSubgroup, eps p g = 1 ∧ ¬ IsOfFinOrder (toCl _ S g) ∧ IsUnit (f (1 - of W (toCl _ S g)))

namespace ValuationRingPoints

theorem exists_dir {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {g : G} (h : ¬ IsOfFinOrder g) : ∃ l : Dir p G, l g ≠ 1 := by
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) G
  contrapose! h
  have : (e g).2 = 1 := funext fun i => h ((Aux.mulHom (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i) (continuous_apply i)).comp ((ContinuousMonoidHom.snd _ _).comp ⟨e.toMonoidHom, e.continuous⟩))
  specialize he (e g).1
  rw [← this, Prod.mk.eta, e.symm_apply_apply] at he
  rw [he]; exact (e g).1.2

theorem rich_nontrivialLocus {M : Type} [Monoid M] (χ : Cl K.toSubgroup S →* M) (l : Dir p (Cl K.toSubgroup S)) {a : K.toSubgroup} (e : eps p a = 1)
    (h1 : l (toCl _ S a) ≠ 1) (h2 : χ (toCl _ S a) ≠ 1) : Aux.Rich K (Subtype.val '' {g : K.toSubgroup | l (toCl _ S g) ≠ 1 ∧ χ (toCl _ S g) ≠ 1}) := fun g hg => by
  lift g to K.toSubgroup using hg.1
  have inj : Function.Injective fun n : ℕ => l (toCl _ S (g * a ^ n)) := fun m n h => by simpa [h1] using congrArg Multiplicative.toAdd h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually (Filter.eventually_cofinite_ne 1))
  obtain ⟨n, le, hn⟩ : ∃ n ≥ N, χ (toCl _ S (g * a ^ n)) ≠ 1 := by
    by_contra! z
    have := z _ N.le_succ
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, z N le_rfl, one_mul] at this
    exact h2 this
  have ha : ↑a ∈ K.toSubgroup ⊓ epsKer p := ⟨a.2, e⟩
  exact Subgroup.le_topologicalClosure _ ((mul_mem_cancel_right (pow_mem (Subgroup.subset_closure (by exact ⟨⟨a, ⟨h1, h2⟩, rfl⟩, ha⟩)) n)).mp
    (Subgroup.subset_closure ⟨⟨_, ⟨hN n le, hn⟩, rfl⟩, mul_mem hg (pow_mem ha n)⟩))

theorem regular {R κ : Type} [CommRing R] [Field κ] {f : Iwasawa W (Cl K.toSubgroup S) →+* R} (nd : Nondeg f) (j : R →+* κ) {Λ : Type} [CommRing Λ] [CA.IsCNL Λ]
    [PComplete p Λ] [Algebra Λ κ] (i : W →+* Λ) (hi : ∀ a, algebraMap Λ κ (i a) = j (f (algebraMap W _ a))) {ρ} (e : (univ K S W).map (j.comp f) = ρ) :
    (∀ w ∈ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ρ g () () ≠ 1) ∧ (∀ w ∈ pPlaces p, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ρ.tate Λ g () () ≠ 1) ∧
      ∀ w ∈ pPlaces p, w ∈ S → Density.SahLemmaHypotheses ρ.lin (testGroup K S) ∧ Density.SahLemmaHypotheses (ρ.tate Λ).lin (testGroup K S) := by
  obtain ⟨χ, hχ⟩ : ∃ χ : K.toSubgroup →* κˣ, ∀ g, χ g = j (f (of W (toCl _ S g))) := ⟨(Units.map (j.comp f).toMonoidHom).comp (universalChar W _ S), fun _ => rfl⟩
  obtain rfl : MatRep.ofChar χ = ρ := e ▸ MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [hχ]
  have tt : ∀ g : K.toSubgroup, (MatRep.ofChar χ).tate Λ g () () = j (f (algebraMap W _ (algebraMap ℤ_[p] W (eps p g)))) / χ g := fun g => by
    rw [tate_ofChar, epsChar_eq (PComplete.mem_maximalIdeal p _) (i.comp (algebraMap _ W)), ← hi]; rfl
  refine (and_assoc.mp <| (and_iff_left_of_imp fun ⟨r1, r2⟩ w a b => ?_).mpr
    ⟨fun w h => (nd.one w h).imp fun g => .imp_right fun u e => (u.map j).ne_zero ?_, fun w h => (nd.dual w h).imp fun g => .imp_right fun u e => (u.map j).ne_zero ?_⟩)
  rotate_right
  · obtain ⟨⟨_, -, z1⟩, _, -, z2⟩ := And.intro (r1 w b) (r2 w a)
    exact ⟨sah_testGroup_of_ne_one _ (fun g h _ => by simp [hχ, h]) z1, sah_testGroup_of_ne_one _ (fun g h e => by rw [tt]; simp [hχ, h, e]) z2⟩
  · rw [MatRep.ofChar_apply] at e; rw [map_sub, map_sub, ← hχ, e]; simp
  · rw [map_sub, map_sub, ← hχ, sub_eq_zero]; exact eq_of_div_eq_one ((tt g).symm.trans e)

theorem form_scale {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (N : Finset σ → R) (a u : R) (x y : σ → R) :
    form (fun J => u * N J) (fun i => a * x i) (fun i => a * y i) = u * a ^ Fintype.card σ * form N x y := by
  simp only [form, Expansion.mono, Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const]
  exact Finset.sum_congr rfl fun J _ => by rw [← J.card_add_card_compl]; ring

theorem expansion_pt {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → Marked p} {z} (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (hS : IsLevel K S) (hT : IsLevel K T)
    (k : S ⊆ T) (kQ : primes K Q ⊆ T) (new : IsNew K S Q) (test : ∀ i, toCl K.toSubgroup S (inK _ (Q i).φ) = 1) (hz : z ∈ etale t S) {Δ : fr.Form T W} (hΔ : fr.IsXi Δ)
    {χ : Z.Twist K} (a : IsPt S χ) {c} (hc : fr.BK .univ χ c) (un : ∀ w ∈ T \ (S ∪ primes K Q), ∀ φ : K.toSubgroup, w.IsFrob K φ → ev S W χ (of W (toCl _ S φ)) ≠ 1) :
    ∃ Δ₀ : (Fin fr.n ⊕ σ → 𝔾 p) → 𝕌 p, Gal.IsGal W (MatRep.ofChar (up χ)) (S ∪ primes K Q) (etale t S) z Δ₀ ∧ ∃ u ≠ 0, ∀ l ∈ DirectionsTrivialOn K T S, ∀ (N : ℤ) (x y : σ → ℕ),
      (∀ i, (l (toCl _ _ (inK _ (Q i).τ))).toAdd = N * x i ∧ (l (toCl _ _ (inK _ (Q i).φ))).toAdd = -(N * y i)) →
      val (taylor k l (Fintype.card σ) Δ) χ c = u * (N : 𝕌 p) ^ Fintype.card σ * form (Gal.num Δ₀ c Q) (fun i => x i) fun i => y i := by
  have := zpFinite hS
  obtain ⟨Δ₁, u, g₁, h⟩ := expansion hp ht hK hS hT k kQ new test hz hΔ
  obtain ⟨hu, h⟩ := h (ev S W χ).toRingHom
  have r := (isRep_up W a hS).mono (Set.subset_union_left (t := primes K Q))
  obtain ⟨Δ₀, -, g₀⟩ := Gal.exists_plucker hp (fr.defect ht hK hS hz) r new
  have τ1 : ∀ i, toCl K.toSubgroup S (inK _ (Q i).τ) = 1 := fun i => by
    rw [inK_of_mem (new.deep i).isTau.1.2, ← cl_coe]; exact cl_tau (new.deep i) (new.not_mem i)
  replace g₀ : Gal.IsGal W (MatRep.ofChar (up χ)) _ _ z Δ₀ := g₀ _ (.id _ _) (by rw [← univ_map W a hS]; simp [test, τ1])
  obtain ⟨v, hv⟩ : ∃ v : (𝕌 p)ˣ, (ev S W χ).toRingHom ∘ Δ₁ = fun g => v * Δ₀ g := by
    let _ := (ev S W χ).toRingHom.toAlgebra
    have ps := (hS.union (isPrimeSet_iUnion fun i => (Q i).w)).1
    have b := g₁.map ps (primeSet_etale ht hK hS).stable ((isRep_universalChar W hS).mono Set.subset_union_left) (ev S W χ).toRingHom (.id _) fun _ => rfl
    rw [univ_map W a hS] at b
    exact (g₀.map ps (primeSet_etale ht hK hS).stable r (.id _) (algebraMap W (Iwasawa W (Cl K.toSubgroup S))) fun a => ((ev S W χ).commutes a).symm).unique b
  refine ⟨Δ₀, g₀, _, mul_ne_zero (hu fun w a φ b => by simpa [sub_eq_zero] using (un w a φ b).symm).ne_zero v.ne_zero, fun l hl N x y e =>
    (h l (fun w h => hl w (hS.2 h)) c (by rw [univ_map W a hS]; exact isCycle_of_blochKato hp hc)).trans ?_⟩
  rw [hv, show Gal.num (fun g => v * Δ₀ g) c Q = fun J => v * Gal.num Δ₀ c Q J from funext fun _ => Gal.app_mul _ _]
  simp only [dv, e, map_mul, map_neg, neg_neg, map_natCast, map_intCast, form_scale, mul_assoc]

end ValuationRingPoints
open ValuationRingPoints IsLocalRing

theorem exists_test_dvd (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (hS : Wide t K S) {𝔽 : Type} [Field 𝔽] (A : ValuationSubring 𝔽)
    (f : Iwasawa W (Cl K.toSubgroup S) →+* A) (nd : Nondeg f) {b : fr.Vec 𝔽}
    (hb : ∀ i, Gal.IsCycle ((MatRep.ofChar (universalChar W K.toSubgroup S)).map (A.subtype.comp f)) (fr.place i).D (b i)) :
    ∃ (T : _) (n : ℕ) (Q : Fin n → Marked p) (h : Test K S T Q), ∃ l ∈ DirectionsTrivialOn K T (pPlaces p), ∀ Δ : fr.Form T W, fr.IsXi Δ →
      ∀ F : fr.Form S W, fr.IsForm F → ∃ a ∈ A, Gal.app (A.subtype.comp f ∘ F) b = a * Gal.app (A.subtype.comp f ∘ taylor h.le l n Δ) b := by
  obtain ⟨hS, ⟨z, hz⟩, -⟩ := hS
  have := zpFinite hS
  let Λ := Iwasawa W (Cl K.toSubgroup S)
  let _ := f.toAlgebra
  let _ := (A.subtype.comp f).toAlgebra
  have rep := isRep_universalChar W hS
  have rA : ((univ K S W).map f).IsRep Λ S := rep.base A
  have level : ∀ {n} {Q : Fin n → Marked p}, IsNew K S Q → (∀ i, toCl K.toSubgroup S (inK _ (Q i).φ) = 1) → ∃ T, Test K S T Q ∧
      (∀ w ∈ T \ (S ∪ primes K Q), ∀ φ : K.toSubgroup, w.IsFrob K φ → IsUnit (f (1 - of W (toCl _ S φ)))) ∧
      ∃ l ∈ DirectionsTrivialOn K T (pPlaces p), ∀ i, l (toCl _ _ (inK _ (Q i).τ)) = .ofAdd 1 ∧ l (toCl _ _ (inK _ (Q i).φ)) = 1 := fun {n Q} new test => by
    obtain ⟨g, e, inf, u⟩ := nd.rich
    obtain ⟨l, hl⟩ := ValuationRingPoints.exists_dir inf
    obtain ⟨χ, hχ⟩ : ∃ χ : Cl K.toSubgroup S →* ResidueField A, ∀ g, IsUnit (f (1 - of W g)) ↔ χ g ≠ 1 :=
      ⟨((residue A).comp f).toMonoidHom.comp (of W), fun g => by rw [← residue_ne_zero_iff_isUnit, map_sub, map_sub, map_one, map_one, sub_ne_zero]; exact ne_comm⟩
    obtain ⟨U, aux, deep, o⟩ := Aux.exists_onto hp (fr.defect ht hK hS hz).complex (hS.union (isPrimeSet_iUnion fun i => (Q i).w)) (ValuationRingPoints.rich_nontrivialLocus χ l e hl ((hχ _).mp u))
    choose h H using exists_takes (.id _) continuous_id hS new o
    obtain ⟨m, hm, e⟩ := (H 1 0).dir
    exact ⟨_, test_of (P := fun g => l g ≠ 1 ∧ χ g ≠ 1) hS new test aux deep l (fun _ => And.left) (H 0 1) fun _ => ⟨rfl, one_ne_zero⟩,
      fun w a φ b => (hχ _).mpr (aux_frob (P := fun g => l g ≠ 1 ∧ χ g ≠ 1) aux w a φ b).2, m, fun w h => hm w (hS.2 h), e⟩
  by_cases! zero : ∀ F : fr.Form S W, fr.IsForm F → Gal.app (A.subtype.comp f ∘ F) b = 0
  · obtain ⟨T, h, -, l, hl, -⟩ := level (Q := Fin.elim0) ⟨nofun, nofun, nofun⟩ nofun
    exact ⟨T, _, _, h, l, hl, fun _ _ F hF => ⟨0, zero_mem _, by rw [zero F hF, zero_mul]⟩⟩
  have two : (2 : 𝔽) ≠ 0 := fun h => by
    obtain ⟨k, e⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
    refine ((isUnit_one_sub_self_of_mem_nonunits _ (PComplete.mem_maximalIdeal p Λ)).map (A.subtype.comp f)).ne_zero ?_
    rw [map_sub, map_one, map_natCast, congrArg (Nat.cast : ℕ → 𝔽) e]; simp [h]
  have alt : ∀ F : fr.Form S W, fr.IsForm F → Alt fr.place (dec K) (localCocycleFunctions · Λ (((univ K S W).map f).map A.subtype)) (A.subtype ∘ f ∘ F) := fun F h =>
    alt_of two (fun x hx i => map_mem_localCocycles (Algebra.ofId Λ 𝔽) (h.cocycleInEachVariable x hx i)) fun x hx i j n e => by simp [h.alt x hx i j n (base_eq e)]
  obtain ⟨F₀, h₀, ne⟩ := zero
  obtain ⟨r, c, eq, cyc, dual⟩ := exists_lattice (Λ := Λ) A (fun _ => rfl) rA hb (alt F₀ h₀) ne
  obtain ⟨r1, r2, s⟩ := ValuationRingPoints.regular nd (residue A) (algebraMap W Λ) (fun _ => rfl) rfl
  obtain ⟨s1, s2⟩ := s _ (B.place_mem 1) (hS.2 (B.place_mem 1))
  obtain ⟨n, Q, new, cos, num⟩ := Gal.exists_num_ne_zero hp hS (isDeepCoset hS) (point_of ht hK hS hz (rep.base (ResidueField A)) r1 r2 cyc dual) subset_rfl s1 s2
  obtain ⟨T, h, un, l, hl, e⟩ := level new fun i => toCl_test (cos i)
  refine ⟨T, n, Q, h, l, hl, fun Δ hΔ F hF => ?_⟩
  obtain ⟨Δ₀, u, g, ex⟩ := ValuationRingPoints.expansion hp ht hK hS h.level h.le (Set.subset_union_right.trans h.subset) new h.test hz hΔ
  have st := (primeSet_etale ht hK hS).stable
  have base := fun (R : Type) [CommRing R] [Algebra Λ R] =>
    g.map (hS.union (isPrimeSet_iUnion fun i => (Q i).w)).1 st (rep.mono Set.subset_union_left) (algebraMap Λ R) (.id Λ) fun _ => rfl
  have unit : IsUnit (Gal.app (f ∘ ValuationRingPoints.part Δ₀ Q .univ) c) := by
    have := num _ (base (ResidueField A))
    rw [num_eq] at this
    rwa [← residue_ne_zero_iff_isUnit, Gal.map_app]
  obtain ⟨a, ha⟩ := (((ex f).1 un).mul unit).dvd (a := Gal.app (f ∘ F) c)
  have := (ex (A.subtype.comp f)).2 l hl b hb
  simp only [Fintype.card_fin, dv, e, toAdd_ofAdd, toAdd_one, map_one, map_zero, neg_zero] at this
  refine ⟨a, a.2, (eq _ (alt F hF)).trans ?_⟩
  rw [this, ha, form, Finset.sum_eq_single_of_mem _ (Finset.mem_univ .univ) fun J _ n => by simp [Expansion.mono, n], num_eq,
    show Gal.app (ValuationRingPoints.part (A.subtype.comp f ∘ Δ₀) Q .univ) b = _ from eq (f ∘ ValuationRingPoints.part Δ₀ Q .univ) (alt_part _ (base 𝔽) st hz Q .univ)]
  simp [Expansion.mono]; ring

theorem exists_test_ne (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (hS : Wide t K S) {t' : Typ B} (ht' : t'.Good) (hK' : t'.Over K)
    (hS' : Wide t' K S) {fr' : Frame t' K} {χ χ' ψ e : Z.Twist K} (he : ∀ g, (up e g : 𝕌 p) = Z.ofZp p (eps p g))
    (a : IsPt S χ) (a' : IsPt S χ') (hψ : IsPt S ψ) (nd : Nondeg (ev S W χ).toRingHom) (nd' : Nondeg (ev S W χ').toRingHom)
    (dist : Function.Injective ![χ, e / χ, χ', e / χ']) {c c'} (hc : fr.Spans .univ χ c) (hc' : fr'.Spans .univ χ' c')
    (rich : ∃ g : K.toSubgroup, eps p g = 1 ∧ ¬ IsOfFinOrder (toCl _ S g) ∧ χ g ≠ 1 ∧ χ' g ≠ 1 ∧ ψ g ≠ 1) :
    ∃ (T : _) (n : ℕ) (Q : Fin n → Marked p) (h : Test K S T Q), (∀ w ∈ T \ (S ∪ primes K Q), ¬ TrivOn (up ψ) w.D) ∧
      ∀ (Δ : fr.Form T W) (Δ' : fr'.Form T W), fr.IsXi Δ → fr'.IsXi Δ' → ∃ l ∈ DirectionsTrivialOn K T S, ∃ m ∈ DirectionsTrivialOn K T S,
        val (taylor h.le l n Δ) χ c * val (taylor h.le m⁻¹ n Δ') χ' c' ≠ val (taylor h.le m n Δ) χ c * val (taylor h.le l⁻¹ n Δ') χ' c' := by
  obtain ⟨hS, ⟨z, hz⟩, -⟩ := hS
  obtain ⟨z', hz'⟩ := hS'.et
  have := zpFinite hS
  obtain ⟨r1, r2, s⟩ := ValuationRingPoints.regular nd (.id _) (.id W) (fun x => ((ev S W χ).commutes x).symm) (univ_map W a hS)
  obtain ⟨r1', r2', s'⟩ := ValuationRingPoints.regular nd' (.id _) (.id W) (fun x => ((ev S W χ').commutes x).symm) (univ_map W a' hS)
  specialize s _ (B.place_mem 1) (hS.2 (B.place_mem 1))
  specialize s' _ (B.place_mem 1) (hS.2 (B.place_mem 1))
  obtain ⟨n, Q, new, cos, gp⟩ := Gal.exists_general_position (A := W) (I := Bool) (ι := fun b => Fin (cond b fr'.n fr.n)) (σ := fun _ => Empty) hp hS (isDeepCoset hS)
    (fun b => MatRep.ofChar (up (cond b χ' χ))) (fun _ => S) (fun b => etale (cond b t' t) S) (cond · z' z) (fun | false => c | true => c') (fun _ => Empty.elim)
    (by simp [primes]) (by
      rintro (_ | _)
      exacts [point_of ht hK hS hz (isRep_up W a hS) r1 r2 (isCycle_of_blochKato hp hc.toBK) (dual_of_spans W hc),
        point_of ht' hK' hS hz' (isRep_up W a' hS) r1' r2' (isCycle_of_blochKato hp hc'.toBK) (dual_of_spans W hc')])
    (by rintro ((_ | _) | _ | _); exacts [s.1, s'.1, s.2, s'.2]) (distinct fun i j h => by
      let k : Bool ⊕ Bool → Fin 4 := Sum.elim (cond · 2 0) (cond · 3 1)
      have tt : ∀ (χ : Z.Twist K) g, (MatRep.ofChar (up χ)).tate W g () () = emb ((e / χ) g : Qp p) := fun χ g => by
        rw [tate_ofChar, epsChar_eq (PComplete.mem_maximalIdeal p _) (algebraMap _ W), Coef.zp, ← he]
        exact (map_div₀ emb _ _).symm.trans (congrArg emb (Units.val_div_eq_div_val _ _).symm)
      have hk : ∀ i g, Sum.elim (fun b => MatRep.ofChar (up (cond b χ' χ))) (fun b => (MatRep.ofChar (up (cond b χ' χ))).tate W) i g () () =
          emb (![χ, e / χ, χ', e / χ'] (k i) g : Qp p) := by
        rintro ((_ | _) | _ | _) g; exacts [MatRep.ofChar_apply _ _ _ _, MatRep.ofChar_apply _ _ _ _, tt χ g, tt χ' g]
      exact (by decide : Function.Injective k) (dist (DFunLike.ext _ _ fun g => Units.ext (emb.injective (by rw [← hk, ← hk, h])))))
  obtain ⟨g, ge, inf, hg⟩ := rich
  obtain ⟨l₀, hl⟩ := ValuationRingPoints.exists_dir inf
  let P : Cl K.toSubgroup S → Prop := fun g => l₀ g ≠ 1 ∧ ev S W χ (of W g) ≠ 1 ∧ ev S W χ' (of W g) ≠ 1 ∧ ev S W ψ (of W g) ≠ 1
  have hP : ∀ g, P (toCl _ S g) ↔ l₀ (toCl _ S g) ≠ 1 ∧ χ g ≠ 1 ∧ χ' g ≠ 1 ∧ ψ g ≠ 1 := fun g => by
    simp [P, a.ev_of hS, a'.ev_of hS, hψ.ev_of hS, up, map_eq_one_iff _ emb.injective]
  obtain ⟨U, aux, deep, o⟩ := Aux.exists_onto_rat (𝒜 := Subtype.val '' {g : K.toSubgroup | P (toCl _ S g)}) hp (fr.defect ht hK hS hz).complex
    (hS.union (isPrimeSet_iUnion fun i => (Q i).w)) (K.isOpen.isOpenMap_subtype_val _ (by
      simp only [hP]
      exact (isOpen_ne.preimage (l₀.comp (toCl _ S)).continuous).inter ((isOpen_ne.preimage χ.continuous).inter
        ((isOpen_ne.preimage χ'.continuous).inter (isOpen_ne.preimage ψ.continuous))))) ⟨g, ⟨g, (hP g).mpr ⟨hl, hg⟩, rfl⟩, g.2, ge⟩
  choose N N0 f H using exists_takes_rat hS new o
  have h := test_of hS new (fun i => toCl_test (cos i)) aux deep l₀ (fun _ => And.left) (H 0 1) (by simp [N0])
  refine ⟨_, _, Q, h, fun w hw tr => ?_, fun Δ Δ' hΔ hΔ' => ?_⟩
  · obtain ⟨φ, hφ⟩ := w.exists_isFrob K
    exact (aux_frob aux w hw ⟨φ, hφ.mem⟩ hφ).2.2.2 (by rw [hψ.ev_of hS, tr _ hφ.mem_D]; rfl)
  have eQ : primes K.toSubgroup (Sum.elim Empty.elim Q) = primes K Q := by ext; simp [primes]
  have new' : IsNew K S (Sum.elim Empty.elim Q) := ⟨Sum.rec nofun new.deep, Sum.rec nofun new.not_mem, by simpa using new.inj⟩
  have kQ := eQ.trans_le (Set.subset_union_right.trans h.subset)
  obtain ⟨D, gD, u, u0, ex⟩ := expansion_pt hp ht hK hS h.level h.le kQ new' (Sum.rec nofun h.test) hz hΔ a hc.toBK
    (by rw [eQ]; exact fun w a φ b => (aux_frob aux w a φ b).2.1)
  obtain ⟨D', gD', u', u0', ex'⟩ := expansion_pt hp ht' hK' hS h.level h.le kQ new' (Sum.rec nofun h.test) hz' hΔ' a' hc'.toBK
    (by rw [eQ]; exact fun w a φ b => (aux_frob aux w a φ b).2.2.1)
  rw [show Fintype.card (Empty ⊕ Fin (n + 1)) = n + 1 by simp] at ex ex'
  obtain ⟨F, F', n1, n2, dir⟩ : ∃ F F' : (Marked p → ℕ) → (Marked p → ℕ) → 𝕌 p, (∀ u, (∀ x y, F x y = u * F' x y) → false = true) ∧
      (∀ u, (∀ x y, F' x y = u * F x y) → true = false) ∧ ∀ x y, ∃ l ∈ DirectionsTrivialOn K _ S, ∃ N : 𝕌 p, N ≠ 0 ∧
        val (taylor h.le l (n + 1) Δ) χ c = u * N * F x y ∧ val (taylor h.le l⁻¹ (n + 1) Δ') χ' c' = u' * ((-1) ^ (n + 1) * N) * F' x y := by
    have np := (gp (fun | false => D | true => D') (by rintro (_ | _); exacts [gD, gD'])).2
    refine ⟨_, _, np false true, np true false, fun x y => ?_⟩
    obtain ⟨N, N0, f, H⟩ := exists_takes_rat hS new o (fun i => x (Q i)) fun i => -y (Q i)
    obtain ⟨l, hl, e⟩ := H.dir
    refine ⟨l, hl, ((N : ℤ) : 𝕌 p) ^ (n + 1), by simpa, ex l hl N _ _ (by simp [e]), ?_⟩
    rw [← neg_pow, ← Int.cast_neg]
    exact ex' l⁻¹ (inv_mem hl) (-N) _ _ (by simp [show ∀ g, l⁻¹ g = (l g)⁻¹ from fun _ => rfl, e])
  by_contra! all
  obtain ⟨x₀, y₀, ne⟩ : ∃ x y, F' x y ≠ 0 := by by_contra! z; cases n2 0 (by simp [z])
  refine Bool.false_ne_true (n1 (F x₀ y₀ / F' x₀ y₀) fun x y => ?_)
  obtain ⟨l, hl, A, A0, l1, l2⟩ := dir x y
  obtain ⟨m, hm, M, M0, m1, m2⟩ := dir x₀ y₀
  have := all l hl m hm
  rw [l1, l2, m1, m2] at this
  rw [div_mul_eq_mul_div, eq_div_iff ne]
  exact mul_left_cancel₀ (a := u * u' * A * M * (-1) ^ (n + 1)) (by simp [u0, u0', A0, M0]) (by linear_combination this)

end ArtinSoluble.C.Mix
