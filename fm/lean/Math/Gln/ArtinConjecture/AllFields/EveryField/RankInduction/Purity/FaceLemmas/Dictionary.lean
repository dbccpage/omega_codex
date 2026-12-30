import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.VersalMatrices
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Versal
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
open Iwasawa (mapCoeff)
variable {p : ℕ} [Fact p.Prime] {O X R K : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b r : ℕ} {S : D.K.Lev} {𝔵 𝔮 z I : Ideal (𝒰 O D.K n)} {C : Cut n}
  [CommRing X] [IsCNL X] [PComplete p X] [CommRing R] [Field K]

theorem quotRep_eq {f : 𝒰 O D.K n →+* R} {ψ} (ρ : MatRep D.K.G (Fin (C.k + 1)) R) (h : ∀ g i l, ρ g i l = ψ g * f (quot O C g i l)) : quotRep C f ψ = ρ :=
  have h (g) : ρ g = ψ g • (quot O C g).map f := Matrix.ext (h g)
  MonoidHom.ext fun g => (Classical.epsilon_spec (p := fun ρ : MatRep D.K.G (Fin (C.k + 1)) R => ∀ g, ρ g = ψ g • (quot O C g).map f) ⟨ρ, h⟩ g).trans (h g).symm

variable (p) in
theorem fac {π : R →+* X} (su : Function.Surjective π) {P : Ideal R} [P.IsPrime] (l : RingHom.ker π ≤ P) :
    ∃ (_ : IsCNL (R ⧸ P)) (_ : PComplete p (R ⧸ P)) (f : X →+* R ⧸ P), IsLocalHom f ∧ ∀ r, f (π r) = Ideal.Quotient.mk P r := by
  obtain ⟨f, e⟩ : ∃ f : X →+* R ⧸ P, ∀ r, f (π r) = Ideal.Quotient.mk P r := ⟨π.liftOfSurjective su ⟨_, l.trans Ideal.mk_ker.ge⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
  have s : Function.Surjective f := Ideal.Quotient.mk_surjective.forall.2 fun r => ⟨_, e r⟩
  have c := isCNL_of_surjective_of_nontrivial f s
  have := IsLocalHom.of_surjective f s
  have pc (Y : Type) [CommRing Y] (_ : IsCNL Y) (f : X →+* Y) (_ : IsLocalHom f) : PComplete p Y ∧ True :=
    ⟨.of_mem (maximalIdeal Y) (map_natCast f p ▸ map_nonunit f _ (PComplete.mem_maximalIdeal p X)), trivial⟩
  exact ⟨c, (pc _ c f this).1, f, this, e⟩

theorem fibre (h : SmoothAt (Algebra.ofId O _) ⊥ I 𝔵) (m : (p : 𝒰 O D.K n) ∈ 𝔵) :
    RegAt (I ⊔ (maximalIdeal O).map (Algebra.ofId O _)) 𝔵 ∧ codim I 𝔵 = codim (I ⊔ (maximalIdeal O).map (Algebra.ofId O _)) 𝔵 + 1 := by
  have := h.prime
  have e : 𝔵.comap (Algebra.ofId O _) = maximalIdeal O := eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance fun e =>
    NeZero.ne (p : O) (e.le (by rwa [Ideal.mem_comap, map_natCast])))
  have s := h.sup e.ge
  rw [bot_sup_eq] at s
  refine ⟨s.regAt (inferInstanceAs (IsRegularLocalRing (ResidueField O))), ?_⟩
  rw [h.codim_eq, e, add_comm, show codim ⊥ (maximalIdeal O) = (maximalIdeal O).height from (RingEquiv.quotientBot O).symm.height_map _,
    IsPrincipalIdealRing.height_eq_one_of_isMaximal _ (IsDiscreteValuationRing.not_isField O)]

section
variable {π : 𝒰 O D.K n →+* X} {ρ : MatRep D.K.G (Fin (C.k + 1)) X} {μ : Iwasawa X S.LevelClassGroup} {B B' : Matrix (Fin r) (Fin r) X} (h : Model S ρ μ B B')
  (su : Function.Surjective π) (eq : ∀ g i l, ρ g i l = π (quot O C g i l))
include h su eq

theorem Model.dict (q : 𝔵.IsPrime) {P : Ideal X} (e : ∀ r, π r ∈ P ↔ r ∈ 𝔵) (m : (p : 𝒰 O D.K n) ∈ 𝔵) :
    (¬ Easy C S 𝔵 ↔ Null S P μ) ∧ (Sim S P μ → Simple C S 𝔵) := by
  obtain ⟨_, _, f, _, hf⟩ := fac p su (P := 𝔵) fun r (z : π r = 0) => (e r).1 (z ▸ zero_mem P)
  obtain rfl : P = (⊥ : Ideal _).comap f := Ideal.ext (su.forall.2 fun r => by rw [e, Ideal.mem_comap, hf, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem])
  have xi (Ξ) : IsXi C S 𝔵 Ξ ↔ Gen S Ξ (ρ.map f) := by
    rw [IsXi, Gen, quotRep_eq (univ S (ρ.map f))]
    intro g i l
    rw [univ_apply, MatRep.map_apply, Matrix.map_apply, eq, hf, RingHom.comp_apply]
  have g := h.gen.map h.rep f
  rw [← null_map, ← sim_map]
  exact ⟨⟨not_imp_comm.1 fun n => ⟨m, _, (xi _).2 g, not_and_or.1 n⟩, fun N ⟨_, Ξ, k, n⟩ => not_and_or.2 n (N.dvd (g.dvd ((xi _).1 k)))⟩,
    fun ⟨N, η, ξ, n⟩ => ⟨m, _, (xi _).2 g, N.1, N.2, η, η.2, ξ, ξ.2, sub_ne_zero.1 n⟩⟩

theorem Model.ranks [q : 𝔮.IsPrime] (l : RingHom.ker π ≤ 𝔮) (ch : (p : 𝒰 O D.K n) ∉ 𝔮) (z : X →+* K) (hp : (p : K) = 0) (k : ∀ r ∈ 𝔮, z (π r) = 0) :
    (Matrix.fromBlocks (B.map z) (B'.map z) 0 (B.map z)).rank + (corank C S 𝔮 0 + corank C S 𝔮 1) ≤ 2 * r := by
  obtain ⟨_, _, f, _, hf⟩ := fac p su l
  obtain ⟨F, hF⟩ : ∃ F, (algebraMap _ 𝔮.ResidueField).comp f = F := ⟨_, rfl⟩
  have e (r) : algebraMap _ 𝔮.ResidueField r = F (π r) := by rw [← hF, RingHom.comp_apply, hf]; rfl
  have key (j : ℤ) (c : ℕ) (hc : c = 0 ∨ c = D.K.q) (hj : ∀ g, (D.K.ε g ^ j).1 = 1 + c * D.K.dε g) : ((B + (c : X) • B').map F).rank + corank C S 𝔮 j = r := by
    obtain ⟨ρ', k⟩ : ∃ ρ' : MatRep D.K.G (Fin (C.k + 1)) X, ∀ g i l, ρ' g i l = padicIntHom p X (D.K.ε g ^ j).1 * ρ g i l :=
      ⟨ρ.twist ((Units.map (padicIntHom p X).toMonoidHom).comp (.mk' (D.K.ε · ^ j) (by simp [mul_zpow]))), fun _ _ _ => rfl⟩
    rw [corank, quotRep_eq (ρ'.map F), ← hF]
    · exact h.rank f hc fun g i l => by rw [MatRep.map_apply, Matrix.map_apply, k, hj, RingHom.comp_apply]
    intro g i l
    rw [MatRep.map_apply, Matrix.map_apply, k, F.map_mul, epow, IsScalarTower.algebraMap_apply O (𝒰 O D.K n), e, e, eq, ← map_padicIntHom₂ (π.comp (algebraMap O _)), RingHom.comp_apply]
  have a := key 0 0 (.inl rfl) (by simp)
  have b := key 1 _ (.inr rfl) fun g => by rw [zpow_one, D.K.ε_eq]
  rw [Nat.cast_zero, zero_smul, add_zero] at a
  obtain ⟨j, pos, hq⟩ := D.K.q_spec
  have := corank_le (z := z) F (su.forall.2 fun r m => k r (by rwa [RingHom.mem_ker, ← e, Ideal.algebraMap_residueField_eq_zero] at m)) (q := D.K.q)
    (by rw [← map_natCast π, ← e, Ne, Ideal.algebraMap_residueField_eq_zero, hq, Nat.cast_pow]; exact mt (q.mem_of_pow_mem _) ch) (by simp [hq, hp, pos.ne']) B B'
  omega

theorem Model.not_easy [𝔮.IsPrime] (l : RingHom.ker π ≤ 𝔮) (ch : (p : 𝒰 O D.K n) ∉ 𝔮) (h₀ : 0 < corank C S 𝔮 0) (h₁ : 0 < corank C S 𝔮 1) (q : 𝔵.IsPrime) (l' : 𝔮 ≤ 𝔵) :
    ¬ Easy C S 𝔵 := fun E => by
  obtain ⟨K, _, z, e⟩ : ∃ (K : Type) (_ : Field K) (z : X →+* K), ∀ r, z (π r) = 0 ↔ r ∈ 𝔵 := by
    obtain ⟨-, -, f, -, hf⟩ := fac p su (l.trans l')
    exact ⟨𝔵.ResidueField, inferInstance, (algebraMap _ _).comp f, fun r => by rw [RingHom.comp_apply, hf]; exact Ideal.algebraMap_residueField_eq_zero⟩
  have hp : (p : K) = 0 := by simpa using (e _).2 E.1
  refine (h.dict su eq q (P := RingHom.ker z) e E.1).1.2 ?_ E
  rw [Null, RingHom.mem_ker, RingHom.mem_ker, ← (h.val z hp).1, ← (h.val z hp).2, ← VersalCorank.two_le_iff]
  have := h.ranks su eq l ch z hp fun r m => (e r).2 (l' m)
  have := VersalCorank.rank_ext (B.map z) (B'.map z)
  rw [Fintype.card_fin] at this; omega

theorem Model.versalConsequences_of_versal [PerfectField (ResidueField X)] [Algebra X K] [CharP K p] (hS : S.Full) (dp : S.IsDeep) (v : IsVersal X S (ρ.base K) {g | ∃ v, Wild v ∧ g ∈ Dec v})
    (ker : RingHom.ker π = sums O C b S) (sm : SmoothAt (Algebra.ofId O _) ⊥ (sums O C b S) z) (hz : ∀ r ∈ z, algebraMap X K (π r) = 0) {U : Type} {d : U → Derivation ℤ X X}
    (V : EisensteinContinuation₃.Versal (algebraMap X K) d B B') (hd : ∀ a c, d a (π (algebraMap O _ c)) = 0) : VersalConsequences C b S z := by
  obtain ⟨J, hJ⟩ : ∃ J, sums O C b S ⊔ (maximalIdeal O).map (Algebra.ofId O _) = J := ⟨_, rfl⟩
  have fib {𝔵} (w : Btw (sums O C b S) 𝔵 z) := fibre (sm.mono w.1 w.2 w.3)
  rw [hJ] at fib
  have loc {𝔵} (w : Btw (sums O C b S) 𝔵 z) (m) := versal_germ V su (ker.trans_le (le_sup_left.trans hJ.le)) (fib w m).1 (fun r m => hz r (w.3 m))
    (s := sums O C b S ∪ Algebra.ofId O _ '' maximalIdeal O) (by rw [Ideal.span_union, Ideal.span_eq]; exact hJ.symm) (by
      rintro a r (m | ⟨c, -, rfl⟩)
      exacts [by rw [show π r = 0 from ker.ge m, map_zero], hd a c])
  have pJ : (p : 𝒰 O D.K n) ∈ J := hJ.le (Ideal.mem_sup_right (map_natCast (Algebra.ofId O (𝒰 O D.K n)) p ▸ Ideal.mem_map_of_mem _ (PComplete.mem_maximalIdeal p O)))
  refine ⟨fun 𝔮 𝔵 q l ch w m c1 h₀ h₁ c => ?_, fun 𝔵 𝔵' w w' m N N' c => ?_⟩
  · have w' : Btw _ 𝔵 z := ⟨w.1, l.trans w.2, w.3⟩
    obtain ⟨A, _, _, f, d, g, V⟩ := loc w' m
    have pA : (p : A) = 0 := (map_natCast _ _).symm.trans (g.zero pJ)
    have pK : (p : ResidueField A) = 0 := by rw [← map_natCast (residue A), pA, map_zero]
    have e (r) : π r ∈ RingHom.ker ((residue A).comp f) ↔ r ∈ 𝔵 := (residue_eq_zero_iff _).trans g.unit.not_left
    obtain ⟨a, s, sa, ra, rs, ht, two⟩ := versal_dim V
    rw [← g.max, germ_height g g.1 g.le le_rfl] at ht
    have one : 1 ≤ codim 𝔮 𝔵 := ENat.one_le_iff_ne_zero.2 fun z => ch (Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.height_eq_zero_iff_eq_bot.1 z).le (Ideal.mem_map_of_mem _ m)))
    have add := codim_add ((sm.mono w.1 w'.2 w.3).regAt (.of_ringEquiv (RingEquiv.quotientBot O).symm)) q l w.2
    rw [c1.antisymm one, (fib w' m).2] at add
    have bound := (ht.trans (WithTop.le_of_add_le_add_right ENat.one_ne_top add.ge)).trans c
    norm_cast at bound
    have rk := h.ranks su eq (ker.trans_le l) ch ((residue A).comp f) pK fun r m => (e r).2 (w.2 m)
    simp only [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero (residue A)), Fintype.card_fin, RingHom.coe_comp, Matrix.map_map] at rs ra rk
    have k : a ^ 2 + s ^ 2 ≤ 1 + a + s := by omega
    have : a ≤ 1 := by clear * - k; nlinarith [Nat.le_mul_self s]
    obtain rfl : a = 1 := by omega
    rw [(h.val f pA).1, (h.val f pA).2] at two
    exact ⟨(h.dict su eq w.1 e m).2 (h.sim hS dp v _ pK (su.forall.2 fun r m => hz r (w.3 ((e r).1 m)))
      ((two.1 (by omega)).imp (residue_eq_zero_iff _).2 (residue_eq_zero_iff _).2) ra), c.trans (by norm_cast; omega)⟩
  obtain ⟨A, _, _, f, d, g, V⟩ := loc ⟨sm.prime, sm.mem, le_rfl⟩ (w.3 m.1)
  have val := h.val f ((map_natCast _ _).symm.trans (g.zero pJ))
  have l := (fib w m.1).1.le; have l' := (fib w' m.2).1.le
  replace N := (h.dict su eq w.1 (P := (𝔵.map (f.comp π)).comap f) (fun _ => g.mem_prime w.1 l w.3) m.1).1.1 N
  replace N' := (h.dict su eq w'.1 (P := (𝔵'.map (f.comp π)).comap f) (fun _ => g.mem_prime w'.1 l' w'.3) m.2).1.1 N'
  rw [Null, Ideal.mem_comap, Ideal.mem_comap, ← val.1, ← val.2] at N N'
  have q := g.isPrime w.1 l w.3
  obtain ⟨_, ht⟩ := versal_prime V (le_maximalIdeal q.1 N.1) (le_maximalIdeal q.1 N.2)
  rw [(fib w m.1).2, ← germ_height g w.1 l w.3] at c
  have e := (Ideal.span_le.2 (Set.pair_subset N.1 N.2)).eq_of_not_lt fun lt =>
    (ht.symm.trans_lt (Ideal.height_strict_mono_of_isPrime lt)).not_ge (WithTop.le_of_add_le_add_right ENat.one_ne_top c : _ ≤ (2 : ℕ∞))
  exact fun r m => (g.mem_prime w'.1 l' w'.3).1 (Ideal.span_le.2 (Set.pair_subset N'.1 N'.2) (e.ge (Ideal.mem_map_of_mem _ m)))
end

theorem Gen.end_seed [IsDomain X] {ρ : MatRep D.K.G (Fin (C.k + 1)) X} {μ} (h : Gen S μ ρ) (rep : ρ.IsRep X S.set) (e : C.k' = 0) (f : 𝒰 O D.K n →+* X) [IsLocalHom f]
    (eq : ∀ g i l, ρ g i l = f (quot O C g i l)) (hp : (p : X) = 0) (t : ∀ j, f ((uS O D.K n).t j) = 0) {x : ArtinAllFields.Pt ℤ_[p] (S.Tor (n + 1)) X}
    (hx : ∀ g i, x.chr (S.glob i (S.toCl g)) = f (((uS O D.K n).x g).y i i)) (sd : S.IsSeed (S.ratios (RingHom.ker x))) (ch : S.IsChain (S.ratios (RingHom.ker x))) :
    Sim S ⊥ μ := by
  have dg (c k g i) : ((uS O D.K n).sub c k).mat g i i = ((uS O D.K n).x g).y (sh c i) (sh c i) :=
    by rw [Sol.mat, toMat, Matrix.of_apply, Gal.wt, Finset.prod_eq_one fun j _ => if_neg (by omega), one_mul]; rfl
  have tri (c k g i l) (lt : l < i) : f (((uS O D.K n).sub c k).mat g i l) = 0 := by
    rw [Sol.mat, toMat, Matrix.of_apply, map_mul, Gal.wt, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨l, by omega⟩), zero_mul]
    rw [if_pos ⟨le_rfl, lt⟩]
    change f (dite ..) = 0
    split_ifs; exacts [t _, map_zero f]
  obtain ⟨a, b, j, H, T⟩ : ∃ (a b : Fin (C.k + 1) → Fin (n + 1)) (j : _), (∀ i, (a i < b i ∧ ((a i).1 + 1 = b i ↔ i = j)) ∧
      ∀ g, ρ g i i = f (((uS O D.K n).x g).y (a i) (a i)) * f (((uS O D.K n).x g⁻¹).y (b i) (b i))) ∧ ((∀ g i l, l < i → ρ g i l = 0) ∨ ∀ g i l, i < l → ρ g i l = 0) := by
    have := C.sum
    have val {k} (c) (i : Fin (k + 1)) (h : c + k ≤ n) : (sh c i : Fin (n + 1)).1 = c + i := Nat.mod_eq_of_lt (by omega)
    cases s : C.first <;> simp only [eq, quot, Cut.c, Cut.c', s, cond_true, cond_false, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, f.map_mul, dg]
    · refine ⟨fun _ => sh 0 (0 : Fin 1), sh (C.k' + 1), 0, fun i => ⟨?_, fun g => rfl⟩, .inr fun g i l h => by rw [tri _ _ _ _ _ h, mul_zero]⟩
      rw [Fin.lt_def, val _ _ (by omega), val _ _ (by omega), Fin.ext_iff]; simp only [Fin.val_zero]; omega
    · refine ⟨sh 0, fun _ => sh (C.k + 1) (0 : Fin 1), .last _, fun i => ⟨?_, fun g => mul_comm _ _⟩, .inl fun g i l h => by rw [tri _ _ _ _ _ h, mul_zero]⟩
      rw [Fin.lt_def, val _ _ (by omega), val _ _ (by omega), Fin.ext_iff]; simp only [Fin.val_zero, Fin.val_last]; omega
  have link {a b : Fin (n + 1)} (lt : a < b) : (S.zeta ∈ S.ratios (RingHom.ker x) a b → a.1 + 1 = b) ∧ (a.1 + 1 = b → S.IsLink (S.ratios (RingHom.ker x) a b)) := by
    obtain ⟨i, -, L, u⟩ := sd b (by omega)
    obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1), c.1 + 1 = b := ⟨⟨b - 1, by omega⟩, by simp; omega⟩
    exact ⟨fun m => by rw [u a lt m, ← u c (by omega) (ch _ _ hc), hc], fun e => u a lt (ch _ _ e) ▸ L⟩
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

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
