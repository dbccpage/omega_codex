import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.WordRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.Surjections

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Field hiding share piece
open GaussianFoundations.Laurent Filter Set CategoryTheory Hall
open FreeRing (of)
open GaussianFoundations (Site)
open QuaternionForms (NRing)

attribute [-simp] End.mul_def End.one_def

variable {K J I A ι 𝔄 D : Type} [OpField K] [RamanujanBound.IsHard (lin K)] [NRing 𝔄] [SmallCategory D] [Abelian D] [RamanujanBound.Length D] {X : D} {σ : 𝔄 →+* End X}
  {𝒰 : Ultrafilter (𝔄 × 𝔄)} {S Q : Set Site}

theorem exists_near_onto (W : Words K 𝔄) (mix : IsMixture σ) (eig : IsEigen σ 𝒰) (cS : S.Countable) (cQ : Q.Countable) (dQ : Disjoint S Q) {t t' : A → 𝔄} {o : A}
    (on : Lies S (t, t')) {ω : ι → End X} (wild : ∀ i, ω i ∈ wildOn σ Q) {F : Hall.Extension.{1} ℤ D} {φ : End (F.J.obj X)} (mφ : φ ∈ wildOn (mapAction σ F.J.toFunctor) S)
    (comm : ∀ a, φ * mapAction σ F.J.toFunctor (t a) = mapAction σ F.J.toFunctor (t' a) * φ)
    (onto : size (mapAction σ F.J.toFunctor (t' o)) ≤ size (mapAction σ F.J.toFunctor (t' o) * φ)) :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Abelian C) (_ : RamanujanBound.Length C) (Z : C) (τ : 𝔄 →+* End Z) (ω' : ι → End Z),
      (∀ f r, (∀ g : GaussianFoundations.Laurent.Sym, (∀ s ∈ Q, g s = s) → Bound.Field.share σ 𝒰 (mixed σ ω g f) = r) → size (mixed τ ω' 1 f) = r) ∧
      ∀ s : Finset A, ∀ ε > 0, ∃ ψ : End Z, (∀ i, Commute (ω' i) ψ) ∧ (∀ a ∈ s, size (τ (t' a) * ψ - ψ * τ (t a)) ≤ ε) ∧ size (τ (t' o)) - size (τ (t' o) * ψ) ≤ ε := by
  have mω (i) : mapAction (.id _) F.J.toFunctor (ω i) ∈ wildOn (mapAction σ F.J.toFunctor) Q := mem_wildOn.2 fun x o =>
    (mem_wildOn.1 (wild i) x o).map (mapAction (.id _) F.J.toFunctor)
  have old (g) (f) : Bound.Field.share (mapAction σ F.J.toFunctor) 𝒰 (mixed (mapAction σ F.J.toFunctor) (fun i => mapAction (.id _) F.J.toFunctor (ω i)) g f) =
    Bound.Field.share σ 𝒰 (mixed σ ω g f) := by rw [mixed_map, Bound.Field.share_map]
  have word (x) : Bound.Field.share (mapAction σ F.J.toFunctor) 𝒰 (mapAction σ F.J.toFunctor x) = Bound.Field.share σ 𝒰 (σ x) := Bound.Field.share_map F.J (σ x)
  obtain ⟨Ω, rfl, hΩ⟩ : ∃ Ω : Option ι → End (F.J.obj X), Ω none = φ ∧ ∀ i, mapAction (.id _) F.J.toFunctor (ω i) = Ω (some i) :=
    ⟨(·.elim φ fun i => mapAction (.id _) F.J.toFunctor (ω i)), rfl, fun _ => rfl⟩
  simp only [hΩ] at mω old
  generalize mapAction σ F.J.toFunctor = ρ at *
  obtain ⟨_, _, _, _, Z, γ, Ω', same⟩ := exists_action (ω := Ω) eig.le (cS.union cQ)
    (Option.forall.2 ⟨wildOn_mono subset_union_left mφ, fun i => wildOn_mono subset_union_right (mω i)⟩)
  have sz (x) : size (γ x) = Bound.Field.share σ 𝒰 (σ x) := by simpa [word] using same 1 (of (.inl x))
  have mem {U i} (m : Ω i ∈ wildOn ρ U) : Ω' i ∈ wildOn γ U := mem_wildOn.2 fun x o => sub_eq_zero.1 <| RamanujanBound.rank_eq_zero_iff.1 <| by
    have := same 1 (of (.inl x) * of (.inr i) - of (.inr i) * of (.inl x))
    simp only [map_sub, map_mul, mixed_word, mixed_wild, one_smul, (mem_wildOn.1 m x o).eq, sub_self, share_zero] at this
    exact this
  obtain ⟨R, _, T, smul, -, host⟩ := (eig.isPure mix W sz).exists_field W
  replace host {κ : Type} {U : Set Site} (c : U.Countable) (i : κ → Option ι) (m : ∀ k, Ω (i k) ∈ wildOn ρ U) :
      ∃ (C : Type) (_ : SmallCategory C) (_ : Abelian C) (_ : RamanujanBound.Length C) (Z : C) (τ : R →+* End Z) (ω' : κ → End Z), (∀ k, ActsOn τ τ U (ω' k)) ∧ (∀ x, size (τ x) = ‖x‖) ∧ ∀ f r,
        (∀ g : GaussianFoundations.Laurent.Sym, (∀ t ∈ U, g t = t) → Bound.Field.share ρ 𝒰 (mixed ρ (fun k => Ω (i k)) g f) = r) → size (mixed (τ.comp T) ω' 1 f) = r := by
    obtain ⟨C, _, _, _, Z, τ, β, on, rk⟩ := host U c
    refine ⟨C, _, _, inferInstance, Z, τ, fun k => β ⟨_, mem (m k)⟩, fun k => on _, (and_iff_right_of_imp fun rk x => ?_).2 fun f r e => ?_⟩
    · have one : RamanujanBound.len Z = 1 := by simpa only [map_one, size_one] using rk 1 1 fun g _ => by simpa only [map_one, eig.share_one] using word 1
      exact (RamanujanBound.rank_action τ x).trans (by simp [one])
    have := rk (FreeRing.map (Sum.map id fun k => ⟨_, mem (m k)⟩) f) r fun g fix => by
      rw [← e g fix, mixed_comp i, ← same, ← mixed_comp]; exact congrArg size (mixed_comp (ρ := γ) (ω := Subtype.val) _ g f).symm
    rw [mixed_comp (ω := β), mixed]; simp only [one_smul]; exact this
  obtain ⟨_, _, _, _, Z, τ, φ, acts, norm, rk⟩ := host cS (fun _ : Unit => none) fun _ => mφ
  have fix {g : GaussianFoundations.Laurent.Sym} (h : ∀ s ∈ S, g s = s) (a) : g • t a = t a ∧ g • t' a = t' a := ⟨congr(($(on.fixed h)).1 a), congr(($(on.fixed h)).2 a)⟩
  have : RamanujanBound.IsHard (lin R) := .map (OpHom.toLin ⟨T.comp W.const, fun g a => by simp [W.const_smul, smul], fun _ => norm_act ..⟩).toEmb
  have near {ε} (s : Finset A) := hall_two_hom (ε := ε) τ τ rfl cS (acts ()) (fun a : s => T (t a)) (fun a => T (t' a)) (fun a => sub_eq_zero.1 <| RamanujanBound.rank_eq_zero_iff.1 <| by
    have := rk (of (.inr ()) * of (.inl (t a)) - of (.inl (t' a)) * of (.inr ())) 0 fun g h => by
      simp only [map_sub, map_mul, mixed_word, mixed_wild, fix h, comm, sub_self, share_zero]
    simp only [map_sub, map_mul, mixed_word, mixed_wild, one_smul] at this; exact this) (fun _ : Unit => 1) fun _ => T (t' o)
  have p := rk (of (.inl (t' o))) _ fun g h => by rw [mixed_word, (fix h o).2]
  have q := rk (of (.inl (t' o)) * of (.inr ())) _ fun g h => by rw [map_mul, mixed_word, mixed_wild, (fix h o).2]
  replace onto := p.trans_le ((share_onto onto).trans q.ge)
  simp only [map_mul, mixed_word, mixed_wild, one_smul, RingHom.comp_apply, norm] at onto
  obtain ⟨C, _, _, _, Z', τ', ω', acts, norm', rk⟩ := host cQ some mω
  refine ⟨C, _, _, inferInstance, Z', τ'.comp T, ω', fun f r e => rk f r fun g h => (old g f).trans (e g h), fun s ε pos => ?_⟩
  obtain ⟨ψ, small, large⟩ := near s pos
  obtain ⟨g, e, off⟩ := (on.mono dQ.subset_compl_right).exists_copy cQ (Nominal.lies ψ)
  have e₁ (a) : g • T (t a) = T (t a) := (smul ..).symm.trans congr(T (($e).1 a))
  have e₂ (a) : g • T (t' a) = T (t' a) := (smul ..).symm.trans congr(T (($e).2 a))
  refine ⟨τ' (g • ψ), fun i => acts i _ off, fun a m => ?_, ?_⟩ <;> simp only [RingHom.comp_apply, ← map_mul, ← map_sub, norm']
  · rw [← e₁, ← e₂, ← smul_mul', ← smul_mul', ← smul_sub, rank_smul, norm_sub_rev]; exact small ⟨a, m⟩
  · have := large ()
    rw [← size_one, ← τ.map_one, norm, norm_one, one_mul, mul_one, ← rank_smul (g := g), smul_mul', e₂, act_one, Category.id_comp] at this
    exact sub_le_iff_le_add'.2 (onto.trans this)

variable {ρ : FreeRing (Gen K J Site I) →+* End X} {T : Set I} {l : Site} {x x' : A → I} {o : A} {u d : FreeRing (A ⊕ Gen K J Site I)}

variable (A) in
abbrev natural {G : Type} (S : Set G) : Subring (FreeRing (A ⊕ G)) := polys {z | z.elim (fun _ => True) (· ∈ S)}

omit [RamanujanBound.IsHard (lin K)] in
theorem subst_mem (m : u ∈ natural A (on Q True Q)) (sub : insert l Q ⊆ S) : subst l x u ∈ polys (on S True S) := map_mem m <| by
  rintro (a | c | j | x) m; exacts [sub (.inl rfl), Lies.mono m fun _ m => sub (.inr m), trivial, sub (.inr m)]

omit [RamanujanBound.IsHard (lin K)] in
theorem rename_subst (m : u ∈ natural A (on Q True Q)) {g : GaussianFoundations.Laurent.Sym} (fix : ∀ s ∈ Q, g s = s) : rename g g (subst l x u) = subst (g l) x u :=
  (RingHom.comp_apply ..).symm.trans <| hom_congr m (by rintro (a | c | j | ⟨s, i⟩) m; exacts [by simp [subst], by simp [subst, Lies.fixed m fix], by simp [subst], by simp [subst, fix s m]])

set_option maxHeartbeats 800000 in
theorem IsMixed.piece_le (h : IsMixed ρ T) (s : Spans ρ T σ) (W : Words K 𝔄) (eig : IsEigen σ 𝒰) (mem : ∀ a, x a ∈ T ∧ x' a ∈ T)
    (idem : ∀ y ∈ ({x, x'} : Set _), IsIdempotentElem (ρ (of (.inr (.inr (l, y o)))))) (dom : Dominates (size ∘ ρ) o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ T)) l x x')
    (cQ : Q.Countable) (off : l ∉ Q) (mu : u ∈ natural A (on Q True Q)) (md : d ∈ natural A (on Q True Q)) :
    piece (Bound.Field.share σ 𝒰 ∘ ρ) o u d l x' ≤ piece (Bound.Field.share σ 𝒰 ∘ ρ) o u d l x := by
  classical
  let B := natural A (gens (J := J) {a : K | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ T))
  obtain ⟨F, φ, comm, onto⟩ := exists_onto (ρ.comp ((subst l x).comp B.subtype)) (ρ.comp ((subst l x').comp B.subtype)) (o := ⟨of (.inl o), of_mem trivial⟩)
    (by simpa [subst] using (idem x' (by simp)).eq) (fun μ _ _ _ t => by
      choose U c _ m using fun p : t × Bool => exists_on (subst l (cond p.2 x x') p.1.1.1)
      obtain ⟨E, _, u, -, d, o⟩ := Hall.exists_units (R := K) (ι := μ) ((countable_iUnion c).insert l)
      have key (b) (f) (n : f ∈ t) (i) (j) := h.commute (m (⟨f, n⟩, b)) (of_mem' (.inl _) ((o i j).mono (d.mono_left ((subset_iUnion U _).trans (subset_insert ..))).subset_compl_left))
      refine ⟨fun i j => ⟨of (.inr (.inl (E i j))), of_mem ((o i j).mono (d.mono_left (by simp)).subset_compl_left)⟩, ?_⟩
      rintro _ (rfl | rfl) <;> simp only [RingHom.comp_apply, Subring.subtype_apply, subst, FreeRing.map_of]
      exacts [⟨h.units u, key true⟩, ⟨h.units u, key false⟩]) (fun u d => dom u.2 d.2) (by simpa [subst] using (idem x (by simp)).eq)
  choose t ot et using fun a => s.word (S := {l}) (of_mem' (.inr (.inr (l, x a))) (by exact ⟨rfl, (mem a).1⟩))
  choose t' ot' et' using fun a => s.word (S := {l}) (of_mem' (.inr (.inr (l, x' a))) (by exact ⟨rfl, (mem a).2⟩))
  obtain ⟨_, _, _, _, Z, τ, ω, rk, near⟩ := exists_near_onto W (h.isMixture s) eig (countable_singleton l) cQ (by simpa) (o := o) (φ := φ)
    (t := t) (t' := t') ((lies_iff (by simp)).2 fun _ e => Prod.ext (funext fun a => (ot a).fixed e) (funext fun a => (ot' a).fixed e)) (ω := fun z => ρ (if z ∈ on Q True Q then of z else 0))
    (fun z => mem_wildOn.2 fun _ o => (h.exactOff s cQ (by split_ifs with m; exacts [of_mem m, zero_mem _]) o).1.symm)
    (mem_wildOn.2 fun a o => by
      obtain ⟨f, m, e⟩ := s.poly (countable_singleton l) o
      rw [show mapAction σ F.J.toFunctor a = mapAction ρ F.J.toFunctor f from congrArg F.J.map (eq_of_copies e)]
      exact .symm <| commute_polys _ m fun z m => by simpa [mapAction, subst, Commute, SemiconjBy] using comm ⟨of (.inr z), of_mem m⟩)
    (fun a => by simpa [mapAction, subst, eq_of_copies (et a), eq_of_copies (et' a)] using comm ⟨of (.inl a), of_mem trivial⟩)
    (by simpa [mapAction, subst, eq_of_copies (et' o)] using onto)
  let γ (t : A → 𝔄) := (mixed τ ω 1).comp (FreeRing.map (Sum.map t id))
  have same {t : A → 𝔄} {x : A → I} (et : ∀ a (g : GaussianFoundations.Laurent.Sym), σ (g • t a) = ρ (rename g g (of (.inr (.inr (l, x a)))))) {f} (m : f ∈ natural A (on Q True Q)) :
      size (γ t f) = Bound.Field.share σ 𝒰 (ρ (subst l x f)) := rk _ _ fun g fix => by
    refine (congrArg _ (hom_congr (f := (mixed ..).comp _) (g := ρ.comp (subst (g l) x)) m (by rintro (a | z) m <;> simp_all [subst]))).trans ?_
    have c := (cQ.insert l).insert (g l)
    refine eig.share_congr c (h.exactOff s c (subst_mem m (insert_subset_insert (subset_insert ..)))) (h.exactOff s c (subst_mem m (subset_insert ..))) fun a o => ?_
    obtain ⟨k, n, e⟩ := s.poly c o
    have := h.symm (.swap l (g l)) (k * subst l x f)
    have fixes (s) (m : s ∉ insert (g l) (insert l Q)) : Equiv.swap l (g l) s = s := Equiv.swap_apply_of_ne_of_ne (m <| .inr <| .inl ·) (m <| .inl ·)
    rw [map_mul, rename_subst m fun s m => Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem m off) (fix s m ▸ g.injective.ne (ne_of_mem_of_not_mem m off)),
      rename_congr (h := 1) (q := id) (mem_on n) fixes fixes, rename_one, Equiv.swap_apply_left, map_mul, map_mul] at this
    rwa [eq_of_copies e]
  have lip (f) : ∃ C : ℝ, ∀ᶠ s : Finset A in atTop, ∀ ε ψ, (∀ i, Commute (ω i) ψ) → (∀ a ∈ s, size (τ (t' a) * ψ - ψ * τ (t a)) ≤ ε) → size (γ t' f * ψ - ψ * γ t f) ≤ C * ε := by
    have z : size (0 : End Z) = 0 := RamanujanBound.rank_zero
    induction f with
    | neg_one => exact ⟨0, .of_forall fun _ _ _ _ _ => by simp only [map_neg, map_one, neg_mul, mul_neg, one_mul, mul_one, sub_self, z, zero_mul, le_rfl]⟩
    | of a => exact a.rec (fun a => ⟨1, (eventually_ge_atTop {a}).mono fun _ m _ _ _ l => by simpa [γ] using l a (m (by simp))⟩) fun i => ⟨0, .of_forall fun _ _ _ c _ => by simp [γ, (c i).eq, z]⟩
    | add a b p q => exact p.elim fun C p => q.elim fun C' q => ⟨C + C', (p.and q).mono fun _ ⟨p, q⟩ ε ψ c l => by
        grw [add_mul C, ← p ε ψ c l, ← q ε ψ c l, ← size_add_le]; exact (congrArg size (by simp only [map_add]; noncomm_ring)).le⟩
    | mul a b p q => exact p.elim fun C p => q.elim fun C' q => ⟨C + C', (p.and q).mono fun _ ⟨p, q⟩ ε ψ c l => by
        grw [add_mul C, ← (size_mul_le _ (γ t b)).trans (p ε ψ c l), ← (size_mul_le' (γ t' a) _).trans (q ε ψ c l), ← size_add_le]
        exact (congrArg size (by simp only [map_mul]; noncomm_ring)).le⟩
  obtain ⟨C, p⟩ := lip (u * d * of (.inl o)); obtain ⟨C', q⟩ := lip (u * (1 - d * of (.inl o)))
  obtain ⟨used, p, q⟩ := (p.and q).exists
  have m := mul_mem mu (sub_mem (one_mem _) (mul_mem md (of_mem' (.inl o) (by exact trivial))))
  simp only [piece, Function.comp_apply, ← same et mu, ← same et' mu, ← same et m, ← same et' m]
  refine le_of_forall_pos_le_add fun δ pos => ?_
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos (1 + C + C')
  obtain ⟨ψ, c, l, big⟩ := near used ε pos
  have := sub_le_of_onto (γ t) (γ t') ψ (of (.inl o)) u d
  rw [show γ t' (of (.inl o)) = τ (t' o) by simp [γ]] at this
  linarith [p ε ψ c l, q ε ψ c l]

end FormsAsCovers.Summit.Far.Orders
