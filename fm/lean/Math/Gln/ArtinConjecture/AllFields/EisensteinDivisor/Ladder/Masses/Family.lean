import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.NuInvariant
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPolynomials
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Axis
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Raising
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FieldTowers.OneStep
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Chart
noncomputable section
namespace ArtinAllFields.EisensteinLadder.MassSymbols
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m j : ℕ} {A : Set (Place p)} {S T V : F.Lev} {γ : 𝔾 p → ℤ_[p]} {f : 𝔾 p → ℤ} {ψ : F.G → ZMod p}

theorem axis_le (h : Axis S γ) (le : S ≤ T) (l : ∀ w ∈ T, w ∉ S → w ∈ nonvanishingPlaces γ F) : Axis T γ := (axis_iff_of_le (axis_iff.1 h).1 le l).2 h

theorem test_conj (h : IsTestFn S f) {s g} (hs : s ∈ F.G) (hg : g ∈ F.G) : f (s * g * s⁻¹) = f g := by
  obtain ⟨U, h⟩ := h
  lift s to F.G using hs
  lift g to F.G using hg
  simpa using h.eq g (g⁻¹ * (s * g * s⁻¹)) (by simp [one_mem])

theorem test_cut (h : IsTestFn S f) {η} (hη : η ∈ S.homs ℤ_[p]) (b) {B : Set (𝔾 p)} (e : ∀ g : F.G, ↑g ∈ B ↔ BaseChange₃.bar η g = b) : IsTestFn S (B.indicator f) := by
  classical
  convert h.mul (isTestFn_of_hom (f := B.indicator 1) hη (fun a => if a = b then 1 else 0) fun g => by simp [Set.indicator_apply, e])
  ext; simp [Set.indicator_apply]

theorem test_step (h : IsTestFn S f) (full : S.Full) (s : F.IsStep F' ψ) (m : ψ ∈ S.homs (ZMod p)) : IsTestFn S (Set.indicator F'.G f) := by
  obtain ⟨η, hη, rfl⟩ := (BaseChange₃.step_lift full s m).1
  exact test_cut h hη 0 s.ker

theorem ok_natCast_mul {f : Fam F O n} (h : Fam.Ok Th f S T) (d : ℕ) : Fam.Ok Th (fun S R _ _ x => d * f S R x) S T where
  map T a b _ _ _ _ _ _ x g c o := by simp only [h.map T a b x g c o, map_mul, map_natCast]
  adm T a b _ _ _ x c s := mul_mem (natCast_mem _ d) (h.adm T a b x c s)
  lower T V a b c _ _ _ x o u o' := congrArg _ (h.lower T V a b c x o u o')

variable [IsLocalRing R] {x : Pt O (S.Tor (n + 2)) R} (H : Hyp Th n) (hA : PartA Th (n + 1)) (hF : F.F1)
include hF

theorem chainPt (h : OnChain Th x) : IsChainPt x.centre := ⟨hF, h.deep, h.large, h.on.near.seed, h.chain⟩

include H hA

theorem exists_pair (h : OnChain Th x) : ∃ θ Ξ : S.BoundedMeasures x.centre, Th.IsKatz θ ∧ IsSelmer Th Ξ :=
  let ⟨θ, a⟩ := (H.one.atLevel h.large (n + 1)).exists_katz _ h.on.near.seed
  let ⟨Ξ, b⟩ := exists_selmer H.one (PartA.carries H.one hA hF h.deep h.large) (chainPt hF h)
  ⟨θ, Ξ, a, b⟩

theorem nu_self {𝔰} {θ Ξ : S.BoundedMeasures 𝔰} (h : OnChain Th x) (le : x.centre ≤ 𝔰) (a : Th.IsKatz θ) (b : IsSelmer Th Ξ) (hγ : Axis S γ) (hf : IsTestFn S f) :
    nu Th γ j f x = mass S γ j f θ x - mass S γ j f Ξ x :=
  nu_eq H.one H.two hA hF a b le_rfl h (fun _ o _ _ _ => by simp [S.loc_of_not_mem o]) (by simp) h.on le hγ hf

theorem nu_map {R' : Type} [CommRing R'] [IsLocalRing R'] (h : OnChain Th x) (g : R →+* R') (o : Th.IsPointOfSheet (x.map g)) (hγ : Axis S γ) (hf : IsTestFn S f) :
    nu Th γ j f (x.map g) = g (nu Th γ j f x) := by
  obtain ⟨θ, Ξ, a, b⟩ := exists_pair H hA hF h
  have le : (x.map g).centre ≤ x.centre := fun c m u => m (u.map g)
  have k {θ : S.BoundedMeasures x.centre} (r : Reduces θ) := mass_map (j := j) r (h.deep.deepLE le_rfl) (h.on.near.over le_rfl) hγ hf g (o.near.over le)
  rw [nu_self H hA hF h le_rfl a b hγ hf, nu_self H hA hF ⟨o, h.deep, h.large, ((chainPt hF h).of_le o.near.seed le).chain⟩ le a b hγ hf, map_sub,
    k a.reduces, k b.reduces]

variable (j) in
theorem ok (hγ : Axis S γ) (hf : IsTestFn S f) {B : F.Lev} (l : ∀ w ∈ B, w ∉ S → w ∈ nonvanishingPlaces γ F) : Fam.Ok Th (nuFam F n Th γ j f) S B := by
  have ax {T} (a : S ≤ T) (b : T ≤ B) := axis_le hγ a fun w m => l w (b m)
  have te {T} (a : S ≤ T) : IsTestFn T f := hf.mono le_rfl a
  refine ⟨fun T a b _ _ _ _ _ _ x g c o => nu_map H hA hF c g o (ax a b) (te a), fun T a b R _ _ x c _ => ?_, fun T V a b c R _ _ x o u o' => ?_⟩
  · obtain ⟨θ, Ξ, k, s⟩ := exists_pair H hA hF c
    rw [nuFam, nu_self H hA hF c le_rfl k s (ax a b) (te a)]
    refine sub_mem ?_ (Subring.subset_closure (.inl (.inr (s.mass_mem H.one (PartA.carries H.one hA hF c.deep c.large) (ax a b) (te a) c.on le_rfl))))
    obtain ⟨⟨d, hd⟩, U, hU⟩ := ax a b, te a
    rw [mass_eq k.reduces (c.deep.deepLE le_rfl) (c.on.near.over le_rfl) hd hU]
    have key {B : Type} [CommRing B] (C : Subring B) N {a : ℕ → B} (m : ∀ i, a i ∈ C) j : newton N a j ∈ C := by
      induction j using Nat.strong_induction_on with | _ j ih
      cases j <;> rw [newton]
      exacts [natCast_mem _ _, sub_mem (mul_mem (neg_mem (add_mem (natCast_mem _ _) (one_mem _))) (m _)) (sum_mem fun i _ => mul_mem (m _) (ih _ (by omega)))]
    have mem i q : ((θ.weier d (x.fin U)).coeff i).coeff q ∈ Th.Adm x .univ := Subring.subset_closure (.inr ⟨θ, d, U, i, q, k, hd.axis, hU.tors, rfl⟩)
    generalize θ.weier d (x.fin U) = W, Th.Adm x .univ = C at mem
    obtain ⟨w, e⟩ := key (MonoidAlgebra.mapRingHom _ C.subtype).range W.natDegree (a := W.reverse.coeff) (fun i => by
      rw [Polynomial.coeff_reverse]; generalize Polynomial.revAt _ i = k
      exact ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm fun q => ⟨_, mem k q⟩), by ext; simp⟩) j
    rw [psum, ← e]
    exact sum_mem fun q _ => zsmul_mem (by simp) _
  · obtain ⟨θ, Ξ, k, s⟩ := exists_pair H hA hF o'
    exact (nu_eq H.one H.two hA hF k s b o u rfl o'.on le_rfl (ax (a.trans b) c) (te (a.trans b))).trans
      ((mass_level H.one H.two hA hF k s (o'.deep.deepLE le_rfl) (o.deep.deepLE b) o'.on le_rfl (ax a (b.trans c)) (ax (a.trans b) c) (te a)).trans
        (nu_self H hA hF o' le_rfl k s (ax a (b.trans c)) (te a)).symm)

theorem nu_sum (h : OnChain Th x) (hγ : Axis S γ) {ι : Type} [Fintype ι] {f' : ι → 𝔾 p → ℤ} (hf : IsTestFn S f) (hf' : ∀ i, IsTestFn S (f' i))
    (e : ∀ g : F.G, PadicInt.toZMod (γ g) = -j → f g = ∑ i, f' i g) : nu Th γ j f x = ∑ i, nu Th γ j (f' i) x := by
  obtain ⟨θ, Ξ, a, b⟩ := exists_pair H hA hF h
  have k {θ : S.BoundedMeasures x.centre} (r : Reduces θ) := mass_sum (j := j) r (h.deep.deepLE le_rfl) (h.on.near.over le_rfl) hγ .univ hf (fun i _ => hf' i)
    fun g m d => e ⟨g, m⟩ (eq_neg_of_add_eq_zero_left (by simpa using FieldTowers₂.toZMod_eq_zero.2 d))
  rw [nu_self H hA hF h le_rfl a b hγ hf, k a.reduces, k b.reduces, ← Finset.sum_sub_distrib]
  exact Fintype.sum_congr _ _ fun i => (nu_self H hA hF h le_rfl a b hγ (hf' i)).symm

theorem nu_fan (h : OnChain Th x) (hγ : Axis S γ) (hj : ¬ p ∣ j) (hf : IsTestFn S f) {ι : Type} [Fintype ι] {a : ι → ZMod p} (inj : a.Injective) {K : ι → Fld E}
    (s : ∀ i, F.IsStep (K i) fun g => ψ g - a i * PadicInt.toZMod (γ g)) (m : ∀ i, (fun g => ψ g - a i * PadicInt.toZMod (γ g)) ∈ S.homs (ZMod p))
    (z : ∀ g : F.G, f g ≠ 0 → ∃ i, a i = ψ g / -j) : nu Th γ j f x = ∑ i, nu Th γ j (Set.indicator (K i).G f) x := by
  classical
  refine nu_sum H hA hF h hγ hf (fun i => test_step hf h.large.toFull (s i) (m i)) fun g e => ?_
  by_cases o : f g = 0
  · simp [Set.indicator_apply, o]
  obtain ⟨k, hk⟩ := z g o
  have q i : (g : 𝔾 p) ∈ ((K i).G : Set (𝔾 p)) ↔ k = i := ((s i).ker g).trans (by
    rw [e, sub_eq_zero, ← div_eq_iff (by rwa [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]), ← hk, inj.eq_iff])
  simp only [Set.indicator_apply, q, Fintype.sum_ite_eq]

theorem exists_pull {S' : F'.Lev} (hs : S.HasStep S' ψ) (hγ : Axis S γ) (hγ' : Axis S' γ) (hj : ¬ p ∣ j) (hf : IsTestFn S f) {l s} (hl : l ∈ S'.homs ℤ_[p])
    (ms : s ∈ F.G) (e : ∀ g h : F'.G, ↑h = s * g * s⁻¹ → (p : ℤ_[p]) ∣ l h - l g - γ g) :
    ∃ f', IsTestFn S' f' ∧ Fam.IsPull Th (nuFam F n Th γ j (Set.indicator F'.G f)) (nuFam F' n Th γ j f') hs := by
  classical
  have hF' := hs.step.f1.2
  have up := hf.mono hs.step.le hs.set_eq.le
  obtain ⟨L, hL⟩ := FieldTowers₂.exists_extend (BaseChange₃.bar l)
  have te b := test_cut up hl b (B := {g | L g = b}) fun g => by rw [hL]; rfl
  refine ⟨_, te 0, fun {R _ _} y c t c' => ?_⟩
  obtain ⟨X, _, _, x, sh, ce, -, un⟩ := (chainPt hF c).exists_sheet H.one
  obtain ⟨on, -, _, pr, -⟩ := sh.spec H.one c.large
  have ce' : (x.pull (S'.toTor S _ hs.step.le)).centre = (y.pull (S'.toTor S _ hs.step.le)).centre :=
    congrArg (Ideal.comap (Iwasawa.push O (S'.toTor S (n + 2) hs.step.le))) ce
  rw [← ce] at t
  have o : OnChain Th x := ⟨on, c.deep, c.large, ce ▸ c.chain⟩
  have o' : OnChain Th (x.pull (S'.toTor S _ hs.step.le)) :=
    ⟨(H.two.baseChange hs x on t _ rfl (by rw [ce']; exact c'.on.near.seed)).1, c'.deep, c'.large, by rw [ce']; exact c'.chain⟩
  obtain ⟨g, rfl, -⟩ := un R y c.on le_rfl
  refine (nu_map H hA hF' o' g c'.on hγ' (te 0)).trans (.trans (congrArg g (mul_left_cancel₀ pr.ne_zero ?_))
    (nu_map H hA hF o g c.on hγ (test_step hf c.large.toFull hs.step hs.mem)).symm)
  rw [← nu_artin H.one H.two hA hF hs o t o' hγ hγ' hf, nu_sum H hA hF' o' hγ' up te fun g _ => by simp [Set.indicator_apply]]
  have per : Function.Periodic (fun b => nu Th γ j (Set.indicator {g | L g = b} f) (x.pull (S'.toTor S _ hs.step.le))) (j : ZMod p) := fun b => by
    obtain ⟨u, v⟩ := nu_conj (j := j) H.one H.two hA hF hs o t o' hγ hγ' (te b) ms
    refine .trans (.symm ((nu_sum H hA hF' o' hγ' u (fun _ : Unit => te (b + j)) fun g q => ?_).trans (Fintype.sum_unique _))) v
    have m : s * g * s⁻¹ ∈ F'.G := (hs.step.ker (⟨s, ms⟩ * ⟨g, hs.step.le g.2⟩ * (⟨s, ms⟩ : F.G)⁻¹)).2
      ((FieldTowers₂.IsAdd.conj hs.step.map_mul _ _).trans ((hs.step.ker ⟨g, hs.step.le g.2⟩).1 g.2))
    have k : L (s * g * s⁻¹) = L g - j := by
      have := FieldTowers₂.toZMod_eq_zero.2 (e g ⟨_, m⟩ rfl)
      simp only [map_sub, q, show ∀ g, PadicInt.toZMod (l g) = L g from congrFun hL] at this
      linear_combination this
    simp [Set.indicator_apply, k, sub_eq_iff_eq_add, test_conj hf ms (hs.step.le g.2)]
  rw [Fintype.sum_congr _ _ fun b => .trans (by
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ b (mt (ZMod.natCast_eq_zero_iff _ _).1 hj)]) (per.nat_mul_eq (b / j : ZMod p).val)]
  simp

end ArtinAllFields.EisensteinLadder.MassSymbols
