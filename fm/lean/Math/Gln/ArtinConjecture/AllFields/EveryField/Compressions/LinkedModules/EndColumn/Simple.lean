import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Fair
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
open Iwasawa (mapCoeff)
variable {p : ℕ} [Fact p.Prime] {O X : Type} [CommRing O] [IsScal p O] [CommRing X] [IsCNL X] [PComplete p X] {D : Setting p} {n b : ℕ} {C : Cut n} {S : D.K.Lev} {𝔰 : Ideal (𝒰 O D.K n)}

variable (C S) in
def IsCol (𝔭 : Ideal (Iwasawa ℤ_[p] (S.Tor (n + 1)))) : Prop := ∀ i l : Fin (n + 1), i < l → i.1 = C.c' ∨ l.1 = C.c' → (i.1 + 1 = l.1 → S.IsLink (S.ratios 𝔭 i l)) ∧ (i.1 + 1 < l.1 → S.zeta ∉ S.ratios 𝔭 i l)

theorem Gen.end_column [IsDomain X] {ρ : MatRep D.K.G (Fin (C.k + 1)) X} {μ} (h : Gen S μ ρ) (rep : ρ.IsRep X S.set) (e : C.k' = 0) (f : 𝒰 O D.K n →+* X) [IsLocalHom f]
    (eq : ∀ g i l, ρ g i l = f (quot O C g i l)) (hp : (p : X) = 0) (t : ∀ j, f ((uS O D.K n).t j) = 0) {x : ArtinAllFields.Pt ℤ_[p] (S.Tor (n + 1)) X}
    (hx : ∀ g i, x.chr (S.glob i (S.toCl g)) = f (((uS O D.K n).x g).y i i)) (col : IsCol C S (RingHom.ker x)) :
    Sim S ⊥ μ := by
  have dg (c k g i) : ((uS O D.K n).sub c k).mat g i i = ((uS O D.K n).x g).y (sh c i) (sh c i) :=
    by rw [Sol.mat, toMat, Matrix.of_apply, Gal.wt, Finset.prod_eq_one fun j _ => if_neg (by omega), one_mul]; rfl
  have tri (c k g i l) (lt : l < i) : f (((uS O D.K n).sub c k).mat g i l) = 0 := by
    rw [Sol.mat, toMat, Matrix.of_apply, map_mul, Gal.wt, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨l, by omega⟩), zero_mul]
    rw [if_pos ⟨le_rfl, lt⟩]
    change f (dite ..) = 0
    split_ifs; exacts [t _, map_zero f]
  obtain ⟨a, b, j, H, T⟩ : ∃ (a b : Fin (C.k + 1) → Fin (n + 1)) (j : _), (∀ i, ((a i < b i ∧ ((a i).1 = C.c' ∨ (b i).1 = C.c')) ∧ ((a i).1 + 1 = b i ↔ i = j)) ∧
      ∀ g, ρ g i i = f (((uS O D.K n).x g).y (a i) (a i)) * f (((uS O D.K n).x g⁻¹).y (b i) (b i))) ∧ ((∀ g i l, l < i → ρ g i l = 0) ∨ ∀ g i l, i < l → ρ g i l = 0) := by
    have := C.sum
    have val {k} (c) (i : Fin (k + 1)) (h : c + k ≤ n) : (sh c i : Fin (n + 1)).1 = c + i := Nat.mod_eq_of_lt (by omega)
    cases s : C.first <;> simp only [eq, quot, Cut.c, Cut.c', s, cond_true, cond_false, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, f.map_mul, dg]
    · refine ⟨fun _ => sh 0 (0 : Fin 1), sh (C.k' + 1), 0, fun i => ⟨?_, fun g => rfl⟩, .inr fun g i l h => by rw [tri _ _ _ _ _ h, mul_zero]⟩
      rw [Fin.lt_def, val _ _ (by omega), val _ _ (by omega), Fin.ext_iff]; simp only [Fin.val_zero, true_or, and_true]; omega
    · refine ⟨sh 0, fun _ => sh (C.k + 1) (0 : Fin 1), .last _, fun i => ⟨?_, fun g => mul_comm _ _⟩, .inl fun g i l h => by rw [tri _ _ _ _ _ h, mul_zero]⟩
      rw [Fin.lt_def, val _ _ (by omega), val _ _ (by omega), Fin.ext_iff]; simp only [Fin.val_zero, Fin.val_last, or_true, and_true]; omega
  have link {a b : Fin (n + 1)} (lt : a < b ∧ (a.1 = C.c' ∨ b.1 = C.c')) : (S.zeta ∈ S.ratios (RingHom.ker x) a b → a.1 + 1 = b) ∧ (a.1 + 1 = b → S.IsLink (S.ratios (RingHom.ker x) a b)) := by
    exact ⟨fun m => by_contra fun _ => (col a b lt.1 lt.2).2 (by omega) m, (col a b lt.1 lt.2).1⟩
  have one (g i) : residue X (f (((uS O D.K n).x g).y i i)) = 1 := by
    simpa [Sol.co, ElementCoordinate.val, sub_eq_zero] using (residue_eq_zero_iff _).2 (map_nonunit f _ (Rep.universalSolution_coord_mem_maximalIdeal (.x g (.y i i))))
  have ex (a b) : ∃ y : ArtinAllFields.Pt ℤ_[p] S.LevelClassGroup X, S.ratios (RingHom.ker x) a b = RingHom.ker y ∧ ∀ g, (y.chr g : X) = x.chr (S.glob a g * S.glob b g⁻¹) :=
    ⟨x.comp ((Iwasawa.push ℤ_[p] (S.glob a / S.glob b)).toRingHom.comp (mapCoeff _ (padicIntHom p ℤ_[p]))), rfl, fun g => congrArg x (by
      change Iwasawa.push _ _ (mapCoeff _ _ (Iwasawa.of _ g)) = Iwasawa.of _ _
      rw [Iwasawa.mapCoeff_of, Iwasawa.push_of, map_inv, ← div_eq_mul_inv]; rfl)⟩
  choose y ker hy using ex
  simp only [ker] at link
  refine h.seed rep D.K.odd hp (fun i => y (a i) (b i)) (fun g i => ?_) (fun g i => ?_) T ((link (H j).1.1).2 ((H j).1.2.2 rfl)) fun i m => (H i).1.2.1 ((link (H i).1.1).1 m)
  · rw [(H i).2, hy, map_mul, Units.val_mul, ← map_inv S.toCl, hx, hx]
  · rw [← residue_eq_zero_iff, (H i).2, map_sub, map_mul, one, one]; simp

theorem sums_column (e : C.k' = 0) (q : 𝔰.IsPrime) (l : (zer D b {C.edge}).all O n S ≤ 𝔰) (ch : (p : 𝒰 O D.K n) ∈ 𝔰) (t : ∀ j, (uS O D.K n).t j ∈ 𝔰) {Y : Type} [CommRing Y]
    (φ : 𝒰 O D.K n →+* Y) (_ : IsCNL Y) (_ : IsDomain Y) (_ : IsLocalHom φ) (ker : ∀ r, φ r = 0 ↔ r ∈ 𝔰) {x : ArtinAllFields.Pt ℤ_[p] (S.Tor (n + 1)) Y}
    (hx : ∀ g i, x.chr (S.glob i (S.toCl g)) = φ (((uS O D.K n).x g).y i i)) (col : IsCol C S (RingHom.ker x)) : Simple C S (sum C 𝔰) := by
  replace l := sums_le_sum l
  obtain ⟨X, _, _, _, π, su, k, -⟩ := sums_ring sols_sums l inferInstance
  obtain ⟨ρ, eq, r, μ, B, B', M⟩ := sums_model e su k
  have hp : (p : Y) = 0 := (map_natCast φ p).symm.trans ((ker _).2 ch)
  have : PComplete p Y := .of_mem (maximalIdeal Y) (hp ▸ zero_mem _)
  obtain ⟨f, hf⟩ : ∃ f : X →+* Y, ∀ r, f (π r) = φ (sumMap O D C r) :=
    ⟨π.liftOfSurjective su ⟨φ.comp (sumMap O D C).toRingHom, fun r m => (ker (sumMap O D C r)).2 (l (k.le m))⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
  have := IsLocalHom.of_surjective π su
  have : IsLocalHom f := ⟨su.forall.2 fun r u => by rw [hf] at u; exact ((u.of_map φ).of_map (sumMap O D C)).map π⟩
  refine (M.dict su eq inferInstance (P := (⊥ : Ideal Y).comap f) (fun r => by rw [Ideal.mem_comap, hf, Ideal.mem_bot, ker, Ideal.mem_comap])
    (by rwa [Ideal.mem_comap, map_natCast])).2 ((sim_map f).1 ((M.gen.map M.rep f).end_column (M.rep.localHom f) e (f.comp π)
      (fun g i l => congrArg f (eq g i l)) hp (fun j => ?_) (fun g i => ?_) col))
  · rw [RingHom.comp_apply, hf, ker, show sumMap O D C ((uS O D.K n).t j) = if j.1 = C.edge then 0 else (uS O D.K n).t j from congrArg (·.t j) (map_sumMap (O := O) (D := D) (C := C))]
    split_ifs; exacts [zero_mem _, t j]
  · rw [hx, RingHom.comp_apply, hf, show sumMap O D C (((uS O D.K n).x g).y i i) = _ from congrArg (fun P => (P.x g).y i i) (map_sumMap (O := O) (D := D) (C := C))]
    exact congrArg φ (if_neg fun ⟨j, _, k⟩ => by omega).symm

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
