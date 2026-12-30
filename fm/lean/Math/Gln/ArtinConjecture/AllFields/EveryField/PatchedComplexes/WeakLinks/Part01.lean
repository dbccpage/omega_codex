import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Ends.Step
noncomputable section
section
namespace ArtinAllFields.Fld.Lev
open ArtinSoluble Iwasawa
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev) {N : ℕ} {O R : Type} [CommRing O] [CommRing R]
structure IsWeakLink (𝔭 : Ideal S.Λ) : Prop where
  prime : 𝔭.IsPrime
  p_mem : (p : S.Λ) ∈ 𝔭
  zeta_mem : S.zeta ∈ 𝔭
  zeta'_mem : S.zeta' ∈ 𝔭
  smooth : ∀ a b : S.Λ, (∀ η ∈ S.homs ℤ_[p], a * S.zetaMul η + b * S.zetaMul (F.dε * η) ∈ 𝔭) → a ∈ 𝔭 ∧ b ∈ 𝔭

def IsWeakSeed (ℓ : Fin N → Fin N → Ideal S.Λ) : Prop :=
  ∀ j : Fin N, 0 < j.1 → ∃ i < j, S.IsWeakLink (ℓ i j) ∧ ∀ k < j, S.zeta ∈ ℓ k j → k = i

variable [PComplete p O]
structure IsWeakSeedPoint (𝔰 : Ideal (S.𝔸 O N)) : Prop where
  prime : 𝔰.IsPrime
  eis_le : S.eis O N ≤ 𝔰
  seed : S.IsWeakSeed (S.ratios 𝔰)

structure NearWeakSeed [IsLocalRing R] (x : Pt O (S.Tor N) R) : Prop where
  complete : IsAdicComplete ((S.eis O N).map x) R
  seed : S.IsWeakSeedPoint x.centre

end ArtinAllFields.Fld.Lev
end

section
namespace ArtinAllFields
open ArtinSoluble Iwasawa Polynomial Fld.Lev IsLocalRing
variable {p : ℕ} [Fact p.Prime]
variable {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [PComplete p O] {N : ℕ}
structure Fld.Lev.NilpotentAtWeakSeed (S : F.Lev) {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R) : Prop where
  seed : S.IsWeakSeedPoint x.centre
  nil : ∃ k : ℕ, S.eis O N ^ k ≤ RingHom.ker x

structure Fld.Lev.IsWeakStalkPoint (S : F.Lev) {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R) : Prop where
  seed : S.IsWeakSeedPoint x.centre
  stalk : IsStalk p x (residue R)
  closed : IsAlgClosed (ResidueField R)

namespace Ends
variable (D : Ends E O) (e : ℕ → Bool)
structure OnWeakSeed {S : F.Lev} {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R) : Prop where
  nil : S.NilpotentAtWeakSeed x
  eq_bot : D.T e x = ⊥

def weakLinkIdeal {S : F.Lev} {R : Type} [CommRing R] (x : Pt O (S.Tor N) R) : Ideal R :=
  sInf {J | IsArtinianRing (R ⧸ J) ∧ ∃ _ : IsLocalRing (R ⧸ J), D.OnWeakSeed e (x.map (Ideal.Quotient.mk J))}

def weakHatIdealZero {S : F.Lev} {R : Type} [CommRing R] (x : Pt O (S.Tor N) R) : Ideal R := D.weakLinkIdeal e x ⊔ (tors O _).map x

structure InductionStepAtWeakSeed {S : F.Lev} {R : Type} [CommRing R] (x : Pt O (S.Tor (N + 1)) R) (μ : Iwasawa R S.LevelClassGroup) : Prop where
  gen : ∃ t ∈ (S.GlobalCharacterIdeal O (Fin.last N)).map x, (S.GlobalCharacterIdeal O (Fin.last N)).map x ≤ D.weakHatIdealZero e x ⊔ Ideal.span {t}
  reduce : ∃ c : (Iwasawa R S.LevelClassGroup)ˣ, μ - c * ∏ i : Fin N, (x.pull (S.glob i.castSucc / S.glob (Fin.last N))).zp.taylor S.zeta ∈
    ((S.eis O _).map x).map (algebraMap R _)
  cut : D.weakLinkIdeal e x ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x =
    D.weakLinkIdeal e (x.pull (S.trunc N)) ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ Ideal.span {S.endLValue (e N) μ}
  ann : (D.weakHatIdealZero e x).colon ((S.GlobalCharacterIdeal O (Fin.last N)).map x : Ideal R) ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x =
    D.weakHatIdealZero e x ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ Ideal.span {S.int μ F.dε}
  cm : IsCM (R ⧸ D.weakHatIdealZero e x)
  flat : ∀ r : R, p * r ∈ D.weakHatIdealZero e x → r ∈ D.weakHatIdealZero e x

structure WeakAtLevel (S : F.Lev) (N : ℕ) : Prop where
  T_map : ∀ e {R R' : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R'] [IsArtinianRing R']
    (x : Pt O (S.Tor N) R) (g : R →+* R'), S.NilpotentAtWeakSeed x → S.NilpotentAtWeakSeed (x.map g) → D.T e (x.map g) = (D.T e x).map g
  step : ∀ (e : ℕ → Bool) {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor (N + 1)) R), S.IsWeakStalkPoint x →
    ∃ μ, ∀ b, D.InductionStepAtWeakSeed (Function.update e N b) x μ
  agree : ∀ e e' {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R), S.IsWeakStalkPoint x →
    ∃ k : ℕ, (S.bdry O N).map x ^ k * D.weakLinkIdeal e x ≤ D.weakLinkIdeal e' x
  central : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O (S.Tor N) R), D.OnWeakSeed D.e₀ x →
    ∀ a ∈ S.U, x.chr (fun _ => a) = 1

structure PartOneWeakLinkStatement : Prop where
  atLevel : ∀ {F : Fld E} {S : F.Lev}, S.Large → ∀ n, D.WeakAtLevel S (n + 1)
  one : ∀ {F : Fld E} {S : F.Lev}, S.Large → ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O (S.Tor 1) R), S.NilpotentAtWeakSeed x →
    (∀ e, D.T e x = (S.GlobalCharacterIdeal O 0).map x) ∧ (D.OnWeakSeed D.e₀ x → ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ →
      D.hecke x (F.prime w) = 1 - Polynomial.C (x.chr (S.glob 0 (S.toCl φ)) : R) * Polynomial.X)

end Ends
end ArtinAllFields
end

section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble Iwasawa Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R]
namespace Patched
variable (Pa : Patched E O)
structure IsWeakSeedWord (δ : S.Tor N →ₜ* Γ) (𝔰 : Ideal (Iwasawa O Γ)) (z : List (S.LevelClassGroup → Iwasawa O Γ)) : Prop
    extends Pa.IsAdapted δ ((S.eis O N).map (push O δ)) 𝔰 z where
  full : S.Ample
  par : IsPar δ
  prime : 𝔰.IsPrime
  seed : S.IsWeakSeedPoint (𝔰.comap (push O δ))

def weakSeedWord (𝔰 : Ideal (S.𝔸 O N)) : List (S.LevelClassGroup → S.𝔸 O N) := Classical.epsilon (Pa.IsWeakSeedWord (.id _) 𝔰)

def toWeakEnds : Ends E O where
  T e F _ N _ _ _ x := OperatorCalculus.ideal x (Pa.on (.id _) e (Pa.weakSeedWord x.centre)) (topDeg F N)
  e₀ _ := true
  hecke {F S N _ _ _} x w := ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (Classical.epsilon <|
    OperatorCalculus.Val x (Pa.on (.id _) (fun _ => true) (Pa.weakSeedWord x.centre)) (topDeg F N) ((Pa.ch (.id (S.Tor N))).hecke _ w i))

end Patched
end ArtinAllFields.CyclicPatchedModules
end

section
namespace ArtinAllFields.Fld.Lev
open ArtinSoluble Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {S' : F'.Lev} {N : ℕ} {O R R' : Type}
  [CommRing O] [PComplete p O] [CommRing R] [CommRing R']
theorem IsWeakLink.exists_minor {𝔭 : Ideal S.Λ} (h : S.IsWeakLink 𝔭) : ∃ η ∈ S.homs ℤ_[p], ∃ η' ∈ S.homs ℤ_[p],
    S.zetaMul η * S.zetaMul (F.dε * η') - S.zetaMul η' * S.zetaMul (F.dε * η) ∉ 𝔭 :=
  Sd.minor (S.homs ℤ_[p]) S.zetaMul (fun η => S.zetaMul (F.dε * η)) h.prime h.smooth

namespace Sd
end Sd
theorem IsWeakSeedPoint.trunc {𝔰 : Ideal (S.𝔸 O (N + 1))} (h : S.IsWeakSeedPoint 𝔰) : S.IsWeakSeedPoint (𝔰.comap (push O (S.trunc N))) := by
  refine ⟨h.prime.comap _, Ideal.map_le_iff_le_comap.1 (le_sup_left.trans (eis_succ.ge.trans h.eis_le)), fun j hj => ?_⟩
  obtain ⟨i, lt, l, u⟩ := h.seed j.castSucc hj
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt lt)
  exact ⟨i, lt, by rwa [ratios_trunc], fun k hk z => Fin.castSucc_inj.1 (u k.castSucc hk (by rwa [ratios_trunc] at z))⟩

variable [IsLocalRing R] [IsLocalRing R'] {x : Pt O (S.Tor N) R}
theorem NearWeakSeed.of_complete [IsAdicComplete (maximalIdeal R) R] (h : S.IsWeakSeedPoint x.centre) : S.NearWeakSeed x :=
  ⟨complete_of_le ‹_› (eis_fg.map x) ((Ideal.map_le_iff_le_comap.2 h.eis_le).trans Ideal.le_radical), h⟩

theorem NearWeakSeed.of_nilpotent (h : S.IsWeakSeedPoint x.centre) {k : ℕ} (hk : S.eis O N ^ k ≤ RingHom.ker x) : S.NearWeakSeed x :=
  ⟨complete_of_nilpotent ⟨k, by rw [← Ideal.map_pow]; exact (Ideal.map_eq_bot_iff_le_ker _).2 hk⟩, h⟩

theorem NearWeakSeed.pComplete (h : S.NearWeakSeed x) : PComplete p R :=
  have := h.complete; .of_mem ((S.eis O N).map x) (map_natCast x p ▸ Ideal.mem_map_of_mem x p_mem_eis)

theorem NearWeakSeed.of_le (h : S.NearWeakSeed x) {M : ℕ} {y : Pt O (S'.Tor M) R} (le : (S'.eis O M).map y ≤ (S.eis O N).map x) (s : S'.IsWeakSeed (S'.ratios y.centre)) : S'.NearWeakSeed y :=
  ⟨complete_of_le h.complete (eis_fg.map y) (le.trans Ideal.le_radical), Ideal.comap_isPrime _ _,
    Ideal.map_le_iff_le_comap.1 (le.trans (Ideal.map_le_iff_le_comap.2 h.seed.eis_le)), s⟩

theorem NearWeakSeed.trunc {x : Pt O (S.Tor (N + 1)) R} (h : S.NearWeakSeed x) : S.NearWeakSeed (x.pull (S.trunc N)) :=
  h.of_le (Ideal.map_le_iff_le_comap.2 fun _ m => Ideal.mem_map_of_mem x (eis_succ.ge (Ideal.mem_sup_left (Ideal.mem_map_of_mem (push O (S.trunc N)) m))))
    h.seed.trunc.seed

end ArtinAllFields.Fld.Lev
end

section
namespace ArtinAllFields.CyclicPatchedModules.PolarWords
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ Γ' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] (χ : S.LevelClassGroup →ₜ* Γ) (μ : Iwasawa O S.LevelClassGroup)
theorem exists_integ_notMem_weakLink {δ : S.Tor N →ₜ* Γ} {𝔰 : Ideal (Iwasawa O Γ)} [pr : 𝔰.IsPrime] (seed : S.IsWeakSeedPoint (𝔰.comap (push O δ)))
    (hμ : Associated μ (mapCoeff S.LevelClassGroup (padicIntHom p O) S.zeta)) (i : Fin N) : ∃ c : ℤ_[p], ∃ η ∈ S.homs (ZMod p),
    integ (∏ j < i, shift (δ.comp (S.glob j)) μ) (divBy O (δ.comp (S.glob i)) fun g => c + (η g).val) ∉ 𝔰 := by
  obtain ⟨τ, a, b⟩ := exists_twist O (δ.comp (S.glob i))
  obtain z | pos := i.1.eq_zero_or_pos
  · refine ⟨1, 0, zero_mem _, ?_⟩
    simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, add_zero, ← Pi.one_def]
    rw [Finset.prod_eq_one fun j m => by have := Finset.mem_Iio.1 m; omega, b _ _ isFn_one, int_one, map_one, map_one]
    exact pr.one_notMem
  obtain ⟨j, lt, l, un⟩ := seed.seed i pos
  have ra (k ζ) : ζ ∈ S.ratios (𝔰.comap (push O δ)) k i ↔ push O (δ.comp (S.glob k) / δ.comp (S.glob i)) (mapCoeff _ (padicIntHom p O) ζ) ∈ 𝔰 := by
    rw [Sd.mem_ratios, Ideal.mem_comap, push_push, show δ.comp (S.glob k / S.glob i) = δ.comp (S.glob k) / δ.comp (S.glob i) by
      ext g; simp only [div_eq_mul_inv]; exact map_mul_inv δ _ _]
  obtain ⟨η, hη, ne⟩ : ∃ η ∈ S.homs ℤ_[p], S.zetaMul η ∉ S.ratios (𝔰.comap (push O δ)) j i := by
    obtain ⟨η, h, η', h', m⟩ := l.exists_minor
    contrapose! m
    exact sub_mem (Ideal.mul_mem_right _ _ (m η h)) (Ideal.mul_mem_right _ _ (m η' h'))
  have h : PadicInt.toZMod ∘ η ∈ S.homs (ZMod p) := ⟨fun a b => by simp [hη.1], fun g hg => by simp [hη.2 g hg]⟩
  have cg {x y} (d : (p : Iwasawa O Γ) ∣ x - y) (m : x ∈ 𝔰) : y ∈ 𝔰 :=
    (𝔰.sub_mem_iff_right m).1 (𝔰.mem_of_dvd d (map_natCast (push O δ) p ▸ seed.eis_le p_mem_eis))
  refine ⟨0, _, h, fun m => ?_⟩
  obtain ⟨u, rfl⟩ := hμ.symm
  simp only [zero_add, b _ _ (isFn_val h), map_prod, a] at m
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_Iio.2 lt), map_mul, mul_assoc] at m
  replace m := cg (der_mul _ _ h) m
  rw [aug_shift, 𝔰.add_mem_iff_left (𝔰.mul_mem_right _ ((ra _ _).1 l.zeta_mem))] at m
  obtain m | m := pr.mem_or_mem m
  · replace m := cg (der_toZMod _ hη) m
    rw [shift_mapCoeff_padicIntHom_eq_taylor, ← apply_zetaMul (isFn_of_mem hη)] at m
    exact ne ((ra _ _).2 m)
  · have v (χ : S.LevelClassGroup →ₜ* Γ) : push O χ u ∉ 𝔰 := 𝔰.notMem_of_isUnit (u.isUnit.map _)
    simp only [map_mul, map_prod, aug_shift, pr.mul_mem_iff_mem_or_mem, pr.prod_mem_iff, v, false_or, or_false, Finset.mem_erase, Finset.mem_Iio] at m
    obtain ⟨k, e, m⟩ := m
    exact e.1 (un k e.2 ((ra _ _).2 m))

end ArtinAllFields.CyclicPatchedModules.PolarWords
end

section
namespace ArtinAllFields.CyclicPatchedModules
open scoped PolarWords
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O}
namespace Patched.Imports
variable (H : Pa.Imports) (hS : S.Ample) {δ : S.Tor (n + 1) →ₜ* Γ} {𝒮 𝒮' : Set (S.Fam (n + 1))} {T : F.Lev}
  {𝔟 𝔰 : Ideal (Iwasawa O Γ)} {z : List (S.LevelClassGroup → Iwasawa O Γ)}
include H hS
theorem exists_weakSeedWord (l2 : S.ZetaDivisorCondition) (par : IsPar δ) [𝔰.IsPrime] (seed : S.IsWeakSeedPoint (𝔰.comap (push O δ))) : ∃ z, Pa.IsWeakSeedWord δ 𝔰 z := by
  have (i : Fin (n + 1)) : ∃ l, IsLetter l ∧ integ (Pa.tail δ le_rfl 0) l ∉ 𝔰 ∧
      Kills ((S.eis O _).map (push O δ)) (δ.comp (S.glob i)) (conv (Pa.tail δ le_rfl (i + 1)) l) := by
    obtain ⟨c, η, hη, u⟩ := PolarWords.exists_integ_notMem_weakLink _ seed (H.ample_zeta hS) i
    obtain ⟨_, k, e⟩ := H.exists_polar hS l2 (δ.comp (S.glob i)) c hη
    have pr : Iwasawa.IsPrimitive (Pa.tail δ le_rfl (i + 1)) := Finset.prod_induction _ _ (fun _ _ a b => isPrimitive_mul.2 ⟨a, b⟩) (.of_isUnit isUnit_one)
      fun _ _ => PolarWords.primitive_shift _ _ (Fld.Lev.ZetaDivisorCondition.primitive l2 (H.ample_zeta hS).dvd)
    obtain ⟨l, h, rfl⟩ := k.1.exists_conv _ pr.residue_mem_nonZeroDivisors
    exact ⟨l, h, by rwa [PolarWords.tail_zero Pa δ i, ← h.integ_conv, ← k.1.integ_conv, e], k.1, fun j m =>
      Ideal.mem_of_dvd _ (Ideal.mem_span_singleton.1 (k.2 j m)) (map_natCast (push O δ) p ▸ Ideal.mem_map_of_mem _ p_mem_eis)⟩
  choose l a b c using this
  exact ⟨.ofFn l, ⟨List.forall_mem_ofFn_iff.2 a, List.forall_mem_ofFn_iff.2 b, fun i => ⟨_, List.mem_map_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩), c i⟩⟩, hS, par, ‹_›, seed⟩

end Patched.Imports
namespace Patched.IsAdapted
end Patched.IsAdapted
end ArtinAllFields.CyclicPatchedModules
end
