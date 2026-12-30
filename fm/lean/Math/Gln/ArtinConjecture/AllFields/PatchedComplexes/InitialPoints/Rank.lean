import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Invariance
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.RankOne
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Link
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}

theorem sup_span_eq (𝔯 : Ideal R) (s : Set R) : 𝔯 ⊔ Ideal.span s = (Ideal.span (Ideal.Quotient.mk 𝔯 '' s)).comap (Ideal.Quotient.mk 𝔯) := by
  rw [← Ideal.map_span, Ideal.comap_map_quotientMk]

theorem isFn_kum_of_ample (hS : S.Ample) {a} (h : a ∈ S.U) : S.IsFn fun g => (S.kummerClass a g).val := isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU (Fld.Lev.Ample.hypU hS) h).1

theorem point_map_parameterIdeal_eq_span (y : Pt O (S.Tor N) R) (i) : (S.GlobalCharacterIdeal O i).map y = Ideal.span (Set.range fun a : S.U => (y.chr (S.emb i a) : R) - 1) := by
  rw [Fld.Lev.GlobalCharacterIdeal, Pt.map_augIdeal, Set.image_image, Set.image_eq_range]; rfl

theorem isRankStep_congr [IsLocalRing R] (hS : S.Ample) {δ : S.H → R} {b m m' 𝔯₀ 𝔞} (h : IsRankStep S δ b m 𝔯₀ 𝔞)
    (c : ∀ f, S.IsFn f → m f - m' f ∈ 𝔯₀ ⊔ Ideal.span (Set.range fun a : S.U => δ a - 1)) : IsRankStep S δ b m' 𝔯₀ 𝔞 := by
  simp only [IsRankStep] at h ⊢
  generalize 𝔯₀ ⊔ Ideal.span (Set.range fun a : S.U => δ a - 1) = 𝔯 at *
  obtain ⟨σ, o, ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, r, ⟨b₁, b₂, b₃⟩, b₄, b₅, b₆, b₇, b₈⟩ := h
  have : Nontrivial (R ⧸ 𝔯) := Ideal.Quotient.nontrivial_iff.2 fun e => a₅ (Ideal.mem_sup_left (e.ge trivial))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := 𝔯))
  have e (f h) := Ideal.Quotient.eq.2 (c f h)
  have k (a : S.U) := e _ (isFn_kum_of_ample hS a.2)
  have u (a : S.U) : IsUnit (m fun g => (S.kummerClass a g).val) ↔ IsUnit (m' fun g => (S.kummerClass a g).val) := by
    rw [← isUnit_map_iff (Ideal.Quotient.mk 𝔯), k, isUnit_map_iff]
  have l : Ideal.Quotient.mk 𝔯 (m 1 + if b then F.q * m F.dε else 0) = Ideal.Quotient.mk 𝔯 (m' 1 + if b then F.q * m' F.dε else 0) := by
    cases b <;> simp [e _ isFn_one, e _ isFn_dε]
  simp only [Reg, sup_span_eq 𝔯, Set.image_insert_eq, Set.image_singleton, Ideal.mem_comap, map_sub, map_mul, l, k, u, e _ isFn_dε] at a₃ a₄ a₅ a₆ r b₂ b₃ b₇ b₈
  refine ⟨σ, o, ⟨a₁, a₂, ?_, a₄, ?_, ?_⟩, ?_, ⟨b₁, ?_, ?_⟩, b₄, b₅, b₆, b₇, ?_⟩ <;>
    simp only [Reg, sup_span_eq 𝔯, Set.image_insert_eq, Set.image_singleton, Ideal.mem_comap, map_sub, map_mul]
  exacts [a₃, a₅, a₆, r, b₂, b₃, b₈]

variable {e : ℕ → Bool} {z : List (S.LevelClassGroup → Iwasawa O Γ)} {x : Pt O Γ R}

theorem IsAdaptedInitialPoint.down [IsLocalRing R] {δ : S.Tor (n + 2) →ₜ* Γ} (h : IsAdaptedInitialPoint Pa δ z x) : IsAdaptedInitialPoint Pa (δ.comp (S.trunc _)) (Pa.down δ (n + 1) z) x :=
  ⟨h.par.trunc, by rw [← Pt.pull_pull]; exact h.seed.trunc, h.ad.down⟩

theorem adapted_pad {δ : S.Tor N →ₜ* Γ} {𝔟 𝔰 z'} (h : Pa.IsAdapted δ 𝔟 𝔰 z) (sub : z ⊆ z')
    (k : ∀ l ∈ z', l ∈ z ∨ IsLetter l ∧ integ (Pa.tail δ le_rfl 0) l ∉ 𝔰) : Pa.IsAdapted δ 𝔟 𝔰 z' :=
  ⟨fun l m => (k l m).elim (h.1 l) (·.1), fun l m => (k l m).elim (h.2 l) (·.2), fun i => (h.3 i).imp fun _ a => ⟨List.map_subset _ sub a.1, a.2⟩⟩

section
variable (H : Pa.Imports) (hS : S.Ample) {δ : S.Tor (n + 1) →ₜ* Γ} {w : End ((Pa.ch δ).Y (S.ends e _))} {j : ℤ}
include H hS

theorem central {a} (ha : a ∈ S.U) : (x.chr (δ fun _ => a) : R) - 1 ∈ OperatorCalculus.ideal x w j := by
  have k := (basic H hS δ e).central a ha
  rw [← mat_smul, ← sub_zero (_ • _)] at k
  have := ((OperatorCalculus.val_one (x := x) (z := w) (j := j)).smul (of O (δ fun _ => a) - 1)).congr (w := w) (f' := 0) (null_self w) (null_op k bot_le)
  rw [mul_one, map_sub, map_one] at this
  exact OperatorCalculus.mem_ideal.2 this

variable [IsCNL R] {𝔞 : Ideal R} {v : End ((Pa.ch δ).Y (S.ends e _)) → R} (d : OperatorCalculus.Defines x (maximalIdeal R) w j 𝔞 v)
include d

theorem central_character_sub_one_mem (a) (ha : a ∈ S.U) : (x.chr (δ fun _ => a) : R) - 1 ∈ 𝔞 := AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => by
  rw [map_sub, map_one]
  exact ((cuts_ideal_val_comp_of_isArtinianRing d q).2.1.trans ((Ideal.map_eq_bot_iff_le_ker _).2 le)).le (central H hS (x := x.map q) ha)

theorem exists_meas [PComplete p R] (χ) : ∃ μ, ∀ f, S.IsFn f → v ((Pa.ch δ).Z _ S (divBy O χ f)) - S.int μ f ∈ 𝔞 := by
  refine exists_measure _ _ fun f f' a b => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => ?_
  obtain ⟨-, i, k⟩ := cuts_ideal_val_comp_of_isArtinianRing d q
  rw [show divBy O χ (f + f') = (1 : Iwasawa O Γ) • divBy O χ f + divBy O χ f' from funext fun g => by simp [divBy, add_smul],
    (basic H hS δ e).linear S le_rfl _ _ _ (isLetter_divBy χ a) (isLetter_divBy χ b), one_smul, map_sub, map_add, sub_eq_zero]
  exact val_unique (k _) ((k _).add (k _)) (i.trans ((Ideal.map_eq_bot_iff_le_ker _).2 le))
end

theorem Inv.reduces (I : Inv S n Pa e) [IsCNL R] [PComplete p R] {δ : S.Tor (n + 2) →ₜ* Γ} (h : IsAdaptedInitialPoint Pa δ z x) {𝔯₀ v μ}
    (d : OperatorCalculus.Defines x (maximalIdeal R) (Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) z)) (topDeg F (n + 1)) 𝔯₀ v)
    (hμ : ∀ f, S.IsFn f → v ((Pa.ch (δ.comp (S.trunc _))).Z _ S (divBy O (δ.comp (S.glob (Fin.last _))) f)) - S.int μ f ∈ 𝔯₀) :
    Reduces (x.pull δ) (𝔯₀ ⊔ (⨆ i, S.GlobalCharacterIdeal O i).map (x.pull (δ.comp (S.trunc _)))) μ := by
  obtain ⟨M, G, m⟩ := I.value_sub_eigenvalue_mem h.par.trunc
  obtain ⟨c, k⟩ := G S le_rfl
  refine Sd.reduces I.imp I.large.1 c fun f hf => ?_
  simpa only [sub_sub_sub_cancel_left] using
    sub_mem (m h.down d _ _ (k _ (isLetter_divBy (δ.comp (S.glob (Fin.last _))) hf))) (Ideal.mem_sup_left (hμ f hf))

theorem rankStep_sup_span_eq {δ : S.H → R} {b m 𝔯₀ 𝔞} (h : IsRankStep S δ b m 𝔯₀ 𝔞) : 𝔞 ⊔ Ideal.span (Set.range fun a : S.U => δ a - 1) =
    𝔯₀ ⊔ Ideal.span (Set.range fun a : S.U => δ a - 1) ⊔ Ideal.span {m 1 + if b then F.q * m F.dε else 0} := by
  obtain ⟨σ, -, s, -, k⟩ := h
  obtain ⟨a, -, u⟩ := s.unit
  have q := k.quot a u
  exact le_antisymm (sup_le (le_sup_left.trans q.le) (le_sup_of_le_left le_sup_right))
    (q.ge.trans (sup_le_sup_left (Ideal.span_mono (by exact Set.singleton_subset_iff.2 ⟨a, rfl⟩)) _))

theorem isFn_end (c : Prop) [Decidable c] : S.IsFn fun g => if c then 1 else F.ε g := by
  split_ifs
  · exact isFn_one
  · simp only [F.ε_eq]; exact isFn_one.add (isFn_dε.smul F.q)

theorem basis_mem {r} {b : Fin (r + 1) → S.H} (h : S.IsUBasis b) (a) : b a ∈ S.U := by
  obtain ⟨_, h, k⟩ := h
  induction a using Fin.cases <;> simp only [h, k, SetLike.coe_mem]

theorem exists_comp {X Y Z : Type} [Monoid X] [Monoid Y] [Monoid Z] (B : Submonoid (X × Y)) (M : Submonoid (Y × Z)) :
    ∃ M' : Submonoid (X × Z), ∀ f a, (f, a) ∈ M' ↔ ∃ g, (f, g) ∈ B ∧ (g, a) ∈ M :=
  ⟨⟨⟨{m | ∃ g, (m.1, g) ∈ B ∧ (g, m.2) ∈ M}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, pair_mul a c, pair_mul b d⟩⟩, 1, one_mem _, one_mem _⟩, fun _ _ => .rfl⟩

section
variable {A : Type} [CommRing A] {r : ℕ} {Y X P : Cx A} {Φ : Frame r Y X} {u : Fin (r + 1) → A} {g : ℤ}

theorem exists_bdry {L dL} (h : Φ.Laws p u g L dL) : ∃ B : Submonoid (End X × End Y),
    ∀ a b, (a, b) ∈ B ↔ ∃ f : Φ.FrameOperator, f.IsBdry u g ∧ f.onX = a ∧ f.onE = b :=
  ⟨⟨⟨{m | ∃ f : Φ.FrameOperator, f.IsBdry u g ∧ f.onX = m.1 ∧ f.onE = m.2}, fun ⟨f, a, b, c⟩ ⟨f', a', b', c'⟩ =>
    ⟨f * f', by simpa using h.isBdry_prod (l := [f, f']) (by simp [a, a']), congr($b' ≫ $b), congr($c' ≫ $c)⟩⟩,
      1, h.isBdry_prod (l := []) (by simp), rfl, rfl⟩, fun _ _ => .rfl⟩

theorem exists_word {L dL} (h : Φ.Laws p u g L dL) {ι : Type} {Z : ι → Φ.FrameOperator} {a : ι → (X ⟶ X)} {b : ι → (Y ⟶ Y)} {z : List ι} {l bound}
    (hZ : ∀ l ∈ z, (Z l).IsZeta p u g ∧ (Z l).onX = a l ∧ (Z l).onE = b l) (hl : l ∈ z)
    (pol : ∀ m ⊆ z, (Z l * (m.map Z).prod * Z l).IsPolar p u g bound) : ∃ w : Φ.FrameOperator, w.IsZeta p u g ∧ w.IsPolar p u g bound ∧
      End.of w.onX = (z.map fun l => End.of (a l)).prod ^ 2 ∧ End.of w.onE = (z.map fun l => End.of (b l)).prod ^ 2 := by
  have ze (m) (k : m ⊆ z) : (m.map Z).prod.IsZeta p u g := h.isZeta_prod (List.forall_mem_map.2 fun l hl => (hZ l (k hl)).1)
  have mp {M : Type} [Monoid M] (φ : Φ.FrameOperator →* M) {c : ι → M} (k : ∀ l ∈ z, φ (Z l) = c l) : φ ((z ++ z).map Z).prod = (z.map c).prod ^ 2 := by
    rw [map_list_prod, List.map_map, List.map_append, List.prod_append, pow_two, List.map_congr_left (f := φ ∘ Z) k]
  refine ⟨_, ze (z ++ z) (by simp), ?_, mp (M := End X) ⟨⟨(·.onX), rfl⟩, fun _ _ => rfl⟩ fun l k => (hZ l k).2.1,
    mp (M := End Y) ⟨⟨(·.onE), rfl⟩, fun _ _ => rfl⟩ fun l k => (hZ l k).2.2⟩
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hl
  have p₁ := (h.isPolar_mul (b := bound) (ze (l :: (t ++ s ++ [l])) (by simp)) (by simpa [mul_assoc] using pol (t ++ s) (by simp)) (ze t (by simp))).2
  rw [← List.prod_append, ← List.map_append] at p₁
  simpa [mul_assoc] using (h.isPolar_mul (ze _ (by simp)) p₁ (ze s (by simp))).1

theorem oneModule_word [IsCNL R] {x : A →+* R} {I 𝔟 : Ideal A} (ff : IsTermwiseFiniteFree P) (line : IsLine P ⊥ 0 I) (bd : ∀ i > 0, Subsingleton (P.X i)) (fl : x.Flat)
    (le : I ≤ 𝔟) (hb : 𝔟 ≤ RingHom.ker ((residue R).comp x)) {π : Y ⟶ P} {k : P ⟶ Y} (s : Y ⟶ Y) {l t : Y ⟶ Y} {a : A}
    (m : ∀ i, OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy 𝔟 0 (l - π ≫ k) i) (ha : (End.of t, a) ∈ eigs I π) : OperatorCalculus.OneModule x (End.of s * (End.of l * End.of t)) 0 := by
  have o := oneModule_factor ff line bd fl π (a • k ≫ s)
  obtain ⟨_, _, d⟩ := OperatorCalculus.exists_defines (J := maximalIdeal _) o.cuts
  have ha : ∀ i, OperatorCalculus.RieszCalculus.HasRankModIdealHomotopy I 0 (t ≫ π - a • π) i := ha
  exact (o.congr (w := End.of ((t ≫ l) ≫ s)) d (null_symm (f := (t ≫ l) ≫ s) (g := π ≫ (a • k ≫ s)) fun i =>
    ((((((m i).pre t).add (((ha i).le le).post k)).post s).le hb).of_eq (by simp)).rankAt)).1
end

theorem topDeg_one : topDeg F (0 + 1) = 0 := by simp [topDeg]

theorem emb_one (a : S.H) : S.emb (0 : Fin 1) a = fun _ => a := funext fun i => by rw [Sheet.emb_apply, if_pos (Subsingleton.elim _ _)]

theorem one (H : Pa.Imports) (hS : S.Ample) (e) {δ : S.Tor (0 + 1) →ₜ* Γ} (par : IsPar δ) : ∃ M, Gens Pa δ e M ∧
    (∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → (End.of ((Pa.ch δ).hecke _ (F.prime w) 1), -of O (δ (S.glob 0 (S.toCl φ)))) ∈ M) ∧
    ∀ {R : Type} [CommRing R] [IsCNL R] {x : Pt O Γ R} {z}, IsAdaptedInitialPoint Pa δ z x → (Pol δ z → x.Flat → OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (0 + 1))) ∧
      ∀ {𝔞 v}, OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (0 + 1)) 𝔞 v →
        𝔞 = (S.GlobalCharacterIdeal O 0).map (x.pull δ) ∧ ∀ f a, (f, a) ∈ M → v f - x a ∈ (S.GlobalCharacterIdeal O 0).map (x.pull δ) := by
  obtain ⟨P, ι, π, ff, line, bd, hι, hZ, hT, pol⟩ := (H.ample hS Γ).one δ par e
  have G : Gens Pa δ e (eigs ((S.GlobalCharacterIdeal O 0).map (push O δ)) π) := fun T le => (hZ T le).imp fun c h l hl => by
    rw [tail_zero, PolarWords.tail_top, mul_one]; exact vanishesMod_of_null (h l hl)
  rw [topDeg_one]
  refine ⟨_, G, fun w hw φ hφ i => (vanishesMod_of_null (hT w hw φ hφ) i).of_eq (by simp), fun {R _ _ x z} h => ⟨?_, fun {𝔞 v} d => ?_⟩⟩
  · rintro ⟨l, hl, k⟩ fl
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hl
    obtain ⟨c, hc⟩ := G S le_rfl
    obtain ⟨a, ha⟩ : ∃ a, (Pa.on δ e t, a) ∈ eigs _ π := ⟨_, pair_prod t fun l hl => hc l (h.ad.letter l (by simp [hl]))⟩
    have le : Ideal.span {(p : Iwasawa O Γ)} ⊔ (S.GlobalCharacterIdeal O 0).map (push O δ) ≤ x.centre :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 (map_natCast (push O δ) p ▸ h.seed.eis_le p_mem_eis))
        (Ideal.map_le_iff_le_comap.2 ((IU_le_eis_ideal 0).trans h.seed.eis_le))
    have m := vanishesMod_of_null (pol l ⟨k.1, fun j hj => Ideal.mem_sup_left (k.2 j hj)⟩)
    rw [on_append, on_cons]
    exact oneModule_word ff line bd fl le_sup_right (fun _ k => (residue_eq_zero_iff _).2 (le k)) _ m ha
  have key (f a) (hf : (f, a) ∈ eigs ((S.GlobalCharacterIdeal O 0).map (push O δ)) π) (r) (hr : v f - r ∈ 𝔞) : r - x a ∈ (S.GlobalCharacterIdeal O 0).map (x.pull δ) :=
    AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => by
      obtain ⟨c, hc, u⟩ := G.word h
      obtain ⟨-, i, k⟩ := cuts_ideal_val_comp_of_isArtinianRing d q
      rw [map_sub, sub_eq_zero]; rw [Ideal.map_le_iff_le_comap] at le
      exact val_eigs (x := q.comp x) ff line bd ((basic H hS δ e).nonpos _ (by simp)) hι (Ideal.map_le_iff_le_comap.2 le) hc (u.map q) hf
        ((k f).iff.2 (by rw [i, ← map_sub]; exact Ideal.mem_map_of_mem q hr))
  refine ⟨le_antisymm (fun r hr => ?_) ?_, fun f a hf => key f a hf _ (by simp)⟩
  · simpa using sub_mem (key 1 1 (one_mem _) (v 1) (by simp)) (key 1 1 (one_mem _) (v 1 - r) (by simpa))
  · rw [point_map_parameterIdeal_eq_span, Ideal.span_le, Set.range_subset_iff]; intro a
    rw [Pt.chr_pull, emb_one]; exact central_character_sub_one_mem H hS d a a.2

theorem Inv.step (I : Inv S n Pa e) {δ : S.Tor (n + 2) →ₜ* Γ} (par : IsPar δ) :
    ∃ B : Submonoid (End ((Pa.ch δ).Y (S.ends e _)) × End ((Pa.ch (δ.comp (S.trunc _))).Y (S.ends e _))),
    (∀ T (h : S ≤ T), ∃ c : Oˣ, ∀ l, IsLetter l → (End.of ((Pa.ch δ).Z _ T l), algebraMap O (Iwasawa O Γ) c •
      End.of ((Pa.ch (δ.comp (S.trunc _))).Z (S.ends e _) T (conv (shift ((δ.comp (S.glob (Fin.last _))).comp (lower h)) (Pa.katz T)) l))) ∈ B) ∧
    (∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → ∀ i, (End.of ((Pa.ch δ).hecke _ (F.prime w) (i + 1)),
      End.of ((Pa.ch (δ.comp (S.trunc _))).hecke (S.ends e _) (F.prime w) (i + 1)) -
        of O (δ (S.glob (Fin.last _) (S.toCl φ))) • End.of ((Pa.ch (δ.comp (S.trunc _))).hecke (S.ends e _) (F.prime w) i)) ∈ B) ∧
    ∀ {R : Type} [CommRing R] [IsCNL R] [FFinite p R] {x : Pt O Γ R} {z 𝔯₀ v}, IsStalk p x (residue R) → IsAdaptedInitialPoint Pa δ z x → Pol δ z →
      OperatorCalculus.Defines x (maximalIdeal R) (Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) z)) (topDeg F (n + 1)) 𝔯₀ v → ∃ 𝔞 v',
      OperatorCalculus.OneModule x (Pa.on δ e z) (topDeg F (n + 2)) ∧ OperatorCalculus.Defines x (maximalIdeal R) (Pa.on δ e z) (topDeg F (n + 2)) 𝔞 v' ∧ IsCyc S (x.pull δ) 𝔞 ∧
      IsRankStep S (fun a => (x.chr (δ (S.emb (Fin.last _) a)) : R)) (e (n + 1))
        (fun f => v ((Pa.ch (δ.comp (S.trunc _))).Z _ S (divBy O (δ.comp (S.glob (Fin.last _))) f))) 𝔯₀ 𝔞 ∧
      𝔯₀ ≤ 𝔞 ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (x.pull δ) ∧ ∀ f g, (f, g) ∈ B → v' f - v g ∈ 𝔞 ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map (x.pull δ) := by
  have hS := I.large.1
  obtain ⟨r, b, Φ, hb, sp, laws, ⟨Z, bound, hZ, pol⟩, bz, bh⟩ := (I.imp.ample hS Γ).framed δ par e
  obtain ⟨B, hB⟩ := exists_bdry laws
  refine ⟨B, fun T h => (bz T h).imp fun c k l hl => (hB _ _).2 (k l hl), fun w hw φ hφ i => (hB _ _).2 (bh w hw φ hφ i), ?_⟩
  rintro R _ _ _ x z 𝔯₀ v st h ⟨l, hl, kl⟩ d
  have := (Near.of_complete h.seed).pComplete
  obtain ⟨w, wz, wp, wX, wE⟩ := exists_word laws (fun l hl => hZ l (h.ad.letter l hl)) hl fun m hm =>
    pol l l m ⟨kl.1, fun j hj => Ideal.mem_sup_left (kl.2 j hj)⟩ ⟨kl.1, fun j hj => Ideal.mem_sup_left (kl.2 j hj)⟩ fun l hl => h.ad.letter l (hm hl)
  replace wX : End.of w.onX = Pa.on δ e z ^ 2 := wX
  replace wE : End.of w.onE = Pa.on (δ.comp (S.trunc _)) e (Pa.down δ (n + 1) z) ^ 2 := by
    rw [wE, Patched.on, Chains.word, Patched.down, tail_last, List.map_map]; rfl
  obtain ⟨R₀, _, _, _, y₀, ι, st₀, loc, -, cm⟩ := exists_stalk p (x.pull (δ.comp (S.trunc _)))
  have o : IsOverStalk δ x y₀ ι := ⟨hS, par, st, st₀, loc, cm.symm, (IU_le_eis_ideal _).trans h.seed.eis_le⟩
  have s₀ : S.IsSeedPt (Pt.centre y₀) := by simpa only [← o.comm, Pt.centre_map] using h.down.seed
  have := isCohenMacaulay_of_isStalk (δ := .id _) st₀ (by rwa [Pt.pull_id])
  have cy := I.isCyc s₀ st₀.flat
  obtain rfl : (Pa.toEnds.hat e y₀).map ι = 𝔯₀ := by rw [← I.hat_map s₀, o.comm, I.hat_eq h.down d]
  obtain ⟨μ, hμ⟩ := exists_meas I.imp hS d (δ.comp (S.glob (Fin.last _)))
  obtain ⟨m, m', un, reg, reg'⟩ := simple o h.seed rfl ((I.reduces h d hμ).mono (le_sup_of_le_left (le_sup_of_le_left (by
    rw [cm, ← Ideal.map_map, ← Ideal.map_sup]
    exact Ideal.map_mono (sup_le (le_maximalIdeal cy.ne) (Ideal.map_le_iff_le_comap.2 (le_sup_right.trans s₀.eis_le)))))))
  have one := I.oneModule (z := Pa.down δ (n + 1) z ++ Pa.down δ (n + 1) z)
    ⟨h.down.1, h.down.2, adapted_pad h.down.3 (List.subset_append_left _ _) fun l k => .inl (by simpa using k)⟩ st.flat
  rw [on_append, ← pow_two, ← wE] at one
  obtain ⟨𝔞, v', one', d', rg, bd⟩ := o.rung (e := e (n + 1)) (v := v) cy laws sp wz wp st.etale hb (fun a => by rw [map_sub, map_one]; rfl) one
    (by rwa [wE, defines_pow two_ne_zero]) (fun s => Ideal.mem_sup_left (hμ _ (isFn_end _)))
    (fun a => Ideal.mem_sup_left (hμ _ (isFn_kum_of_ample hS (basis_mem hb a)))) rfl m m' un reg reg'
  rw [wX, show topDeg F (n + 1) - F.d * (n + 1 : ℕ) = topDeg F (n + 2) by
    rw [topDeg, topDeg, Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]; push_cast; ring] at one' d'
  refine ⟨𝔞, v', oneModule_of_pow two_ne_zero one', (defines_pow two_ne_zero).1 d', o.isCyc cy rg (central_character_sub_one_mem I.imp hS d'),
    isRankStep_congr hS rg fun f hf => Ideal.mem_sup_left (sub_mem_comm_iff.1 (hμ f hf)), ?_, fun f g k => ?_⟩
  · simp only [point_map_parameterIdeal_eq_span, Pt.chr_pull, rankStep_sup_span_eq rg]; exact le_sup_of_le_left le_sup_left
  · obtain ⟨f, k', rfl, rfl⟩ := (hB _ _).1 k
    exact bd f k'

theorem Z_smul (H : Pa.Imports) (hS : S.Ample) (δ : S.Tor (n + 1) →ₜ* Γ) (le : S ≤ T) {l} (hl : IsLetter l) (c : Iwasawa O Γ) :
    (Pa.ch δ).Z (S.ends e _) T (c • l) = c • (Pa.ch δ).Z _ T l := by
  simpa only [sub_smul, one_smul, sub_add_cancel] using (basic H hS δ e).linear T le (c - 1) l l hl hl

theorem inv (H : Pa.Imports) (hS : S.Polar) (e) : ∀ n, Inv S n Pa e
  | 0 => ⟨H, hS, fun par => by
    obtain ⟨M, G, -, k⟩ := one H hS.1 e par
    refine ⟨M, G, fun st h pol => ?_⟩
    have o := (k h).1 pol st.flat
    obtain ⟨𝔞, v, d⟩ := OperatorCalculus.exists_defines (J := maximalIdeal _) o.cuts
    obtain ⟨rfl, m⟩ := (k h).2 d
    have := isCohenMacaulay_of_isStalk st h.seed
    have := (Near.of_complete h.seed).pComplete
    exact ⟨_, v, o, d, isCyc_one hS.1 ((flat_par par).comp st.flat) ((IU_le_eis_ideal 0).trans h.seed.eis_le), fun f a k => Ideal.mem_sup_left (m f a k)⟩⟩
  | n + 1 => ⟨H, hS, fun {Γ _ _ _ δ} par => by
    have I := inv H hS e n
    obtain ⟨B, bz, -, k⟩ := I.step par
    obtain ⟨M, G, m⟩ := I.value_sub_eigenvalue_mem par.trunc
    obtain ⟨M', hM⟩ := exists_comp B M
    refine ⟨M', fun T le => ?_, fun {R _ _ _ x z} st h pol => ?_⟩
    · obtain ⟨c, a⟩ := bz T le
      obtain ⟨c', b⟩ := G T le
      refine ⟨c' * c, fun l hl => (hM _ _).2 ⟨_, a l hl, ?_⟩⟩
      have cv := hl.conv (shift ((δ.comp (S.glob (Fin.last _))).comp (lower le)) (Pa.katz T))
      have := b _ (cv.smul (algebraMap O _ c))
      rwa [Z_smul H hS.1 _ le cv, cv.integ_smul, hl.integ_conv, ← tail_zero, ← Algebra.smul_def, smul_smul] at this
    obtain ⟨v, d⟩ := I.defines h.down
    obtain ⟨𝔞, v', o, d', cy, -, le, bd⟩ := k st h pol d
    refine ⟨𝔞, v', o, d', cy, fun f a hf => ?_⟩
    obtain ⟨g, a₁, a₂⟩ := (hM _ _).1 hf
    have l (i) := sup_le_sup_left (Ideal.map_mono (f := x.pull δ) (le_iSup (S.GlobalCharacterIdeal O) i)) 𝔞
    rw [← sub_add_sub_cancel _ (v g)]
    refine add_mem (l _ (bd f g a₁)) (sup_le (le.trans (l _)) ?_ (m h.down d g a a₂))
    rw [Ideal.map_iSup, ← Pt.pull_pull]
    exact iSup_le fun i => (Sheet.map_globalCharacterIdeal_trunc _ i).trans_le (le_sup_right.trans (l _))⟩

end ArtinAllFields.CyclicPatchedModules.Sd
