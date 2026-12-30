import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.LargeLevels
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Supports
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Riesz
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Compression
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
namespace ArtinAllFields.CyclicPatchedModules
open scoped PolarWords
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O}

theorem isSupport_ends (e : ℕ → Bool) : S.IsSupport (S.ends e N) := fun _ _ a ⟨⟨t, b⟩, h⟩ =>
  ⟨⟨t, PolarWords.below_trans a b⟩, fun s e => h s (PolarWords.squeeze (funext e ▸ a) b)⟩
theorem isSupport_raise {T : F.Lev} (le : S ≤ T) {𝒮 : Set (S.Fam N)} (h : S.IsSupport 𝒮) : T.IsSupport (raise T 𝒮) := by
  rintro I J b ⟨K, m, e⟩
  let j (v : S.primes) : T.primes := ⟨v, T.mem_primes.2 (le (S.mem_primes.1 v.2))⟩
  exact ⟨I ∘ j, h _ K (fun v => by rw [← e (j v) v rfl]; exact b (j v)) m, fun v w e => congrArg I (Subtype.ext e)⟩
theorem ends_congr {e e' : ℕ → Bool} (h : ∀ j, 0 < j → j < N → e j = e' j) : S.ends e N = S.ends e' N :=
  Set.ext fun _ => and_congr_right' (forall₂_congr fun _ _ => exists_congr fun m => and_congr_right fun l => by rw [h m l m.2])
theorem IsPar.trunc {δ : S.Tor (n + 1) →ₜ* Γ} (h : IsPar δ) : IsPar (δ.comp (S.trunc n)) :=
  let ⟨ρ, e⟩ := h
  ⟨.comp ⟨MonoidHom.pi fun i => Pi.evalMonoidHom _ i.castSucc, continuous_pi fun _ => continuous_apply _⟩ ρ,
    fun t => funext fun i => (congrFun (e (S.trunc n t)) i.castSucc).trans (Fin.snoc_castSucc (α := fun _ => S.H) ..)⟩
theorem isLetter_divBy (χ : S.LevelClassGroup →ₜ* Γ) {f : F.G → ℤ_[p]} (h : S.IsFn f) : IsLetter (divBy O χ f) := PolarWords.isLetter_dividedLetter χ (isLetter_padicIntHom_comp h.continuous)

namespace Patched.Imports
variable (H : Pa.Imports) (hS : S.Ample) {δ : S.Tor (n + 1) →ₜ* Γ} {𝒮 𝒮' : Set (S.Fam (n + 1))} {T : F.Lev}
  {𝔟 𝔰 : Ideal (Iwasawa O Γ)} {z : List (S.LevelClassGroup → Iwasawa O Γ)}
include H hS

theorem Z_sub_mem (h𝒮 : S.IsSupport 𝒮) (le : S ≤ T) {l l' : T.LevelClassGroup → Iwasawa O Γ} (h : IsLetter l) (h' : IsLetter l') (m : ∀ g, l g - l' g ∈ 𝔟) :
    (Pa.ch δ).Z 𝒮 T l - (Pa.ch δ).Z 𝒮 T l' ∈ 𝔟 • (⊤ : Submodule (Iwasawa O Γ) ((Pa.ch δ).Y 𝒮 ⟶ (Pa.ch δ).Y 𝒮)) := by
  obtain ⟨r, a, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian 𝔟)
  obtain ⟨k, hk, e⟩ := (PolarWords.letter_sub h h').exists_sum a m
  rw [eq_add_of_sub_eq e]
  refine And.right (a := IsLetter (∑ i, a i • k i + l')) ?_
  induction (Finset.univ : Finset (Fin r)) using Finset.induction with
  | empty => rw [Finset.sum_empty, zero_add, sub_self]; exact ⟨h', zero_mem _⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_assoc, ((H.ample hS Γ).basic δ 𝒮 h𝒮).linear T le _ _ _ (hk i) ih.1, add_sub_assoc]
    exact ⟨((hk i).smul _).add ih.1, add_mem (Submodule.smul_mem_smul (Submodule.subset_span ⟨i, rfl⟩) trivial) ih.2⟩

theorem equiv_off (h𝒮 : S.IsSupport 𝒮) (h𝒮' : S.IsSupport 𝒮') {b : S.𝔸 O (n + 1)}
    (hb : ∀ I, S.IsFamily I → ¬ (I ∈ 𝒮 ↔ I ∈ 𝒮') → b ∈ S.famIdeal O I) :
    ∃ (k : ℕ) (f : (Pa.ch δ).Y 𝒮 ⟶ (Pa.ch δ).Y 𝒮') (g : (Pa.ch δ).Y 𝒮' ⟶ (Pa.ch δ).Y 𝒮),
      OperatorCalculus.Htpy (f ≫ g) (push O δ b ^ k • 𝟙 _) ∧ OperatorCalculus.Htpy (g ≫ f) (push O δ b ^ k • 𝟙 _) ∧ ∀ a : Name S S _,
        OperatorCalculus.Htpy ((Pa.ch δ).op 𝒮 a ≫ f) (f ≫ (Pa.ch δ).op 𝒮' a) ∧ OperatorCalculus.Htpy ((Pa.ch δ).op 𝒮' a ≫ g) (g ≫ (Pa.ch δ).op 𝒮 a) := by
  have B := (H.ample hS Γ).basic δ (𝒮 ∪ 𝒮') fun I J b m => m.imp (h𝒮 I J b) (h𝒮' I J b)
  obtain ⟨K, f, g, sp, e, k⟩ := B.strata 𝒮 Set.subset_union_left h𝒮
  obtain ⟨K', f', g', sp', e', k'⟩ := B.strata 𝒮' Set.subset_union_right h𝒮'
  obtain ⟨_, ⟨k⟩⟩ := k b fun I m n f => hb I f fun e => n (m.elim id e.2)
  obtain ⟨_, ⟨k'⟩⟩ := k' b fun I m n f => hb I f fun e => n (m.elim e.1 id)
  exact (PolarWords.off_of_split sp e k).both (PolarWords.off_of_split sp' e' k')

theorem exists_up (l2 : S.ZetaDivisorCondition) (χ : S.LevelClassGroup →ₜ* Γ) {l : S.LevelClassGroup → Iwasawa O Γ} (h : IsLetter l) :
    ∃ k, IsLetter k ∧ conv (shift χ (Pa.katz S)) k = l :=
  h.exists_conv _ (PolarWords.primitive_shift χ _ (Fld.Lev.ZetaDivisorCondition.primitive l2 (H.ample_zeta hS).dvd)).residue_mem_nonZeroDivisors

theorem exists_polar (l2 : S.ZetaDivisorCondition) (χ : S.LevelClassGroup →ₜ* Γ) (c : ℤ_[p]) {η : F.G → ZMod p} (hη : η ∈ S.homs (ZMod p)) :
    ∃ l, Kills (Ideal.span {(p : Iwasawa O Γ)}) χ l ∧ conv (shift χ (Pa.katz S)) l = divBy O χ fun g => c + (η g).val := by
  obtain ⟨l, h, k, e⟩ := (l2 (H.ample_zeta hS).dvd).2 (H.ample_zeta hS).symm.dvd (H.ample_mem hS) c hη
  refine ⟨PolarWords.dv χ l, ⟨PolarWords.isLetter_dividedLetter χ h, fun j m => ?_⟩, by rw [PolarWords.conv_shift_dividedLetter χ _ h, e]; rfl⟩
  rw [PolarWords.integ_shift_dividedLetter χ j h, Ideal.mem_span_singleton, ← map_natCast (algebraMap O _)]; exact map_dvd _ (k j m)

theorem exists_seedWord (l2 : S.ZetaDivisorCondition) (par : IsPar δ) [𝔰.IsPrime] (seed : S.IsSeedPt (𝔰.comap (push O δ))) : ∃ z, Pa.IsSeedWord δ 𝔰 z := by
  have (i : Fin (n + 1)) : ∃ l, IsLetter l ∧ integ (Pa.tail δ le_rfl 0) l ∉ 𝔰 ∧
      Kills ((S.eis O _).map (push O δ)) (δ.comp (S.glob i)) (conv (Pa.tail δ le_rfl (i + 1)) l) := by
    obtain ⟨c, η, hη, u⟩ := PolarWords.exists_eigen _ seed (H.ample_zeta hS) i
    obtain ⟨_, k, e⟩ := H.exists_polar hS l2 (δ.comp (S.glob i)) c hη
    have pr : Iwasawa.IsPrimitive (Pa.tail δ le_rfl (i + 1)) := Finset.prod_induction _ _ (fun _ _ a b => isPrimitive_mul.2 ⟨a, b⟩) (.of_isUnit isUnit_one)
      fun _ _ => PolarWords.primitive_shift _ _ (Fld.Lev.ZetaDivisorCondition.primitive l2 (H.ample_zeta hS).dvd)
    obtain ⟨l, h, rfl⟩ := k.1.exists_conv _ pr.residue_mem_nonZeroDivisors
    exact ⟨l, h, by rwa [PolarWords.tail_zero Pa δ i, ← h.integ_conv, ← k.1.integ_conv, e], k.1, fun j m =>
      Ideal.mem_of_dvd _ (Ideal.mem_span_singleton.1 (k.2 j m)) (map_natCast (push O δ) p ▸ Ideal.mem_map_of_mem _ p_mem_eis)⟩
  choose l a b c using this
  exact ⟨.ofFn l, ⟨List.forall_mem_ofFn_iff.2 a, List.forall_mem_ofFn_iff.2 b, fun i => ⟨_, List.mem_map_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩), c i⟩⟩, hS, par, ‹_›, seed⟩

theorem riesz_ker (par : IsPar δ) (h : Pa.IsAdapted δ 𝔟 𝔰 z) (le : (S.eis O _).map (push O δ) ≤ 𝔟) (e : ℕ → Bool) {x : Pt O Γ R}
    (nil : 𝔟 ≤ RingHom.ker x) (un : ∀ a ∉ 𝔰, IsUnit (x a)) : OperatorCalculus.Riesz x (Pa.on δ e z) := by
  induction n using Nat.strong_induction_on generalizing z with | _ n ih
  have hp : (p : Iwasawa O Γ) ∈ 𝔟 := le (map_natCast (push O δ) p ▸ Ideal.mem_map_of_mem _ p_mem_eis)
  have lp := (Ideal.span_singleton_le_iff_mem _).2 (nil hp)
  have iu := ((Ideal.map_mono (IU_le_eis_ideal (Fin.last n))).trans le).trans nil
  obtain ⟨l, m, k⟩ : ∃ l ∈ z, Kills 𝔟 (δ.comp (S.glob (Fin.last n))) l := by
    obtain ⟨_, m', k⟩ := h.polar (Fin.last n)
    obtain ⟨l, m, rfl⟩ := List.mem_map.1 m'
    exact ⟨l, m, by rwa [Fin.val_last, PolarWords.tail_top, (h.letter l m).conv_one] at k⟩
  obtain ⟨l', k', cg⟩ := PolarWords.kills_congr k hp
  have K (I) : Kills (Ideal.span {(p : Iwasawa O Γ)} ⊔ I) (δ.comp (S.glob (Fin.last n))) l' := ⟨k'.1, fun j m => Ideal.mem_sup_left (k'.2 j m)⟩
  have nu {n} (δ : S.Tor (n + 1) →ₜ* Γ) {l l'} (a : IsLetter l) (b : IsLetter l') (c) :=
    PolarWords.null_of_mem nil (H.Z_sub_mem hS (δ := δ) (isSupport_ends e) le_rfl a b c)
  rcases n with _ | n
  · obtain ⟨P, ι, π, ff, -, -, -, ev, -, po⟩ := (H.ample hS Γ).one δ par e
    obtain ⟨c, ev⟩ := ev S le_rfl
    refine PolarWords.riesz_one ff π ((Pa.ch δ).Z _ S) (fun l m => ⟨_, ?_, PolarWords.null_of_null iu (ev l (h.letter l m))⟩) m fun i =>
      OperatorCalculus.RieszCalculus.of_eq ((nu δ k.1 k'.1 cg i).add (PolarWords.null_of_null (sup_le lp iu) (po l' (K _)) i)) (sub_add_sub_cancel ..)
    have := un _ (h.unit l m)
    rw [PolarWords.tail_succ _ _ _ le_rfl, PolarWords.tail_top, one_mul] at this
    rw [Algebra.smul_def, map_mul]; exact ((c.isUnit.map _).map _).mul this
  have r := ih n n.lt_succ_self par.trunc (PolarWords.adapted_down h) (Ideal.map_le_iff_le_comap.2 fun a m => by
    rw [Ideal.mem_comap, ← push_push]; exact le (Ideal.mem_map_of_mem _ (eis_succ.ge (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m)))))
  rw [Patched.on, Patched.down, Chains.word, List.map_map, PolarWords.tail_succ _ _ _ le_rfl, PolarWords.tail_top, one_mul, PolarWords.comp_lower] at r
  obtain ⟨s, t, rfl⟩ := List.append_of_mem m
  obtain ⟨ls, -, lt⟩ := (List.forall_mem_append.1 h.letter).imp_right List.forall_mem_cons.1
  obtain ⟨_, b, Φ, ⟨u, b0, b1⟩, sp, laws, ⟨f, _, hf, po⟩, -⟩ := (H.ample hS Γ).framed δ par e
  have bU : ∀ a, b a ∈ S.U := Fin.cases (b0 ▸ (u _).2) fun a => b1 a ▸ (u _).2
  let Z' (l) := (Pa.ch (δ.comp (S.trunc _))).Z (S.ends e _) S (conv (shift (δ.comp (S.glob (Fin.last _))) (Pa.katz S)) l)
  refine (PolarWords.riesz_step laws sp (sup_le lp (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => iu ?_))) f ((Pa.ch δ).Z _ S) Z' (s := s) (t := t)
    (fun a m => hf a (List.forall_mem_append.2 ⟨ls, List.forall_mem_cons.2 ⟨k'.1, lt⟩⟩ a m)) (po l' l' _ (K _) (K _) (List.forall_mem_append.2 ⟨lt, ls⟩))
    (r.congr (PolarWords.wd_congr (Z := Z') (nu _ (k.1.conv _) (k'.1.conv _) fun g => ?_) s t))).congr
    (PolarWords.wd_congr (Z := (Pa.ch δ).Z _ S) (nu δ k'.1 k.1 fun g => sub_mem_comm_iff.1 (cg g)) s t)
  · rw [Fld.Lev.GlobalCharacterIdeal, Fld.Lev.Sd.map_augIdeal]; exact of_sub_one_mem_augIdeal ⟨_, ⟨_, bU a, rfl⟩, rfl⟩
  · rw [PolarWords.conv_eq k.1, PolarWords.conv_eq k'.1, ← PolarWords.integ_sub k.1 k'.1]; exact (PolarWords.letter_sub k.1 k'.1).integ_mem _ cg

theorem riesz (par : IsPar δ) (h : Pa.IsAdapted δ 𝔟 𝔰 z) (le : (S.eis O _).map (push O δ) ≤ 𝔟) (e : ℕ → Bool) {x : Pt O Γ R}
    (nil : ∀ a ∈ 𝔟, IsNilpotent (x a)) (un : ∀ a ∉ 𝔰, IsUnit (x a)) : OperatorCalculus.Riesz x (Pa.on δ e z) := by
  have := isLocalHom_of_le_jacobson_bot (nilradical R) Ideal.radical_le_jacobson
  exact (H.riesz_ker hS par h le e (x := (Ideal.Quotient.mk (nilradical R)).comp x) (fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (nil a m))
    fun a m => (un a m).map (Ideal.Quotient.mk _)).of_ker (fun _ m => mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 m)) fun _ => this.1 _
end Patched.Imports

theorem Kills.exists_congr {𝔟 : Ideal (Iwasawa O Γ)} {χ : S.LevelClassGroup →ₜ* Γ} {l} (h : Kills 𝔟 χ l) (hp : (p : Iwasawa O Γ) ∈ 𝔟) :
    ∃ l', Kills (Ideal.span {(p : Iwasawa O Γ)}) χ l' ∧ ∀ g, l g - l' g ∈ 𝔟 := PolarWords.kills_congr h hp

namespace Patched.IsAdapted
variable {𝔟 𝔰 : Ideal (Iwasawa O Γ)} {z : List (S.LevelClassGroup → Iwasawa O Γ)}

theorem down {δ : S.Tor (n + 1) →ₜ* Γ} (h : Pa.IsAdapted δ 𝔟 𝔰 z) : Pa.IsAdapted (δ.comp (S.trunc n)) 𝔟 𝔰 (Pa.down δ n z) := PolarWords.adapted_down h

theorem map {δ : S.Tor N →ₜ* Γ} (h : Pa.IsAdapted δ 𝔟 𝔰 z) {Γ' : Type} [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] (φ : Γ →ₜ* Γ')
    {𝔟' 𝔰' : Ideal (Iwasawa O Γ')} (hb : 𝔟 ≤ 𝔟'.comap (push O φ)) (hs : 𝔰'.comap (push O φ) ≤ 𝔰) :
    Pa.IsAdapted (φ.comp δ) 𝔟' 𝔰' (z.map (push O φ ∘ ·)) := by
  refine ⟨List.forall_mem_map.2 fun l m => PolarWords.letter_push φ (h.letter l m), List.forall_mem_map.2 fun l m => ?_, fun i => ?_⟩
  · rw [← PolarWords.map_tail, PolarWords.integ_push φ (h.letter l m)]; exact fun e => h.unit l m (hs e)
  · obtain ⟨_, m', k⟩ := h.polar i
    obtain ⟨l, m, rfl⟩ := List.mem_map.1 m'
    refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem m), ?_⟩
    rw [← PolarWords.map_tail, PolarWords.conv_push φ (h.letter l m)]
    refine ⟨PolarWords.letter_push φ k.1, fun j m => ?_⟩
    have := hb (k.2 j m)
    rwa [Ideal.mem_comap, ← PolarWords.integ_push φ k.1, PolarWords.map_shift] at this
end Patched.IsAdapted

end ArtinAllFields.CyclicPatchedModules
