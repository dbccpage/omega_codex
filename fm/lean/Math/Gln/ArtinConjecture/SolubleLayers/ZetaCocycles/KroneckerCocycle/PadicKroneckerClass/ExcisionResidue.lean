import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PadicKroneckerClass.CechChains
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.CauchyFantappieSymbol
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
namespace ArtinSoluble.Z.K.PadicKroneckerClass
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' n'' I I' : Type} [Fintype n] [Fintype n']
  [Fintype n''] {S : Smoothing k n} {U : I → Set (n → Af k)} {T T' Z : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]}
  {R : Subring ℂ_[p]} {r : ℕ}
variable {d : ℕ} {s : List I} {c u : List I → Fn k p n} {z L : Ch k p n I}

theorem O.cob (h : ∀ t : List I, t.length + 1 = s.length → c t ∈ O X (T ∩ meet U t) R) : cob c s ∈ O X (T ∩ meet U s) R :=
  cob_mem fun t ht l => O.anti (inter_subset_inter_right _ (meet_anti ht)) (h t l)

variable (X U T R d c) in
structure Cyc : Prop where
  mem : ∀ s, s.length = d → c s ∈ O X (T ∩ meet U s) R
  cob : ∀ s, s.length = d + 1 → cob c s ∈ FunctionsZeroModulo X (T ∩ meet U s) 0

variable (X U T d L) in
structure IsLoc : Prop where
  bound : ∀ c a, Cyc X U T ⊤ d c → (∀ s, s.length = d → c s ∈ FunctionsZeroModulo X (T ∩ meet U s) a) → ‖L c‖ ≤ ‖a‖
  witt : ∀ c, Cyc X U T (Witt p) d c → L c ∈ Witt p
  cob : ∀ u : List I → Fn k p n, (∀ s, s.length + 1 = d → u s ∈ O X (T ∩ meet U s) ⊤) → L (cob u) = 0

variable {e : Fn k p n →ₗ[ℂ_[p]] Fn k p n}

variable (e) in
def mv : (List I → Fn k p n) →ₗ[ℂ_[p]] List (Option I) → Fn k p n := (coboundaryLinearMap₂ ∘ₗ ext₀ - ext₀ ∘ₗ coboundaryLinearMap₂) ∘ₗ e.compLeft _

theorem mv_apply : mv e c = fun s => cob (ext₀ fun t => e (c t)) s - ext₀ (cob fun t => e (c t)) s := rfl
@[simp] theorem mv_some : mv e c (s.map some) = 0 := by simp [mv_apply, cob_map]
theorem cob_mv (s) : cob (mv e c) s = -mv e (cob c) s := by
  have : ∀ c : List I → Fn k p n, cob (cob c) = 0 := fun _ => funext fun _ => cob_cob
  simp [mv_apply, cob_sub, map_cob, this]

theorem mv_mem (P : Set (n → Af k) → AddSubgroup (Fn k p n)) (anti : ∀ {T T' F}, T' ⊆ T → F ∈ P T → F ∈ P T') {s : List (Option I)}
    (h : ∀ t : List I, t.length + 1 = s.length → e (c t) ∈ P (T ∩ meet U t)) : mv e c s ∈ P (meet (add T U) s) := by
  obtain ⟨t, rfl⟩ | m := pure_or s
  · simp
  · simpa [mv_apply, ext₀_none _ m] using cob_ext₀ P anti m h

theorem Cov.exists_loc (C : Cov X S U Z) (hd : d ≠ 0) (hz : z ∈ Chain X U d) (cyc : bd z ∈ Null X S U) : ∃ L,
    (∀ T, ST X S T → Z ⊆ T → IsLoc X U T d L) ∧ ∀ c, (∀ s, s.length = d → c s ∈ SheafSections₂ X S (meet U s) ⊤) → (∀ s, cob c s ∈ FunctionsZeroModulo X (meet U s) 0) → L c = z c := by
  obtain ⟨e, he⟩ := exists_proj C.good
  obtain ⟨T₀, t₀, l₀⟩ := C.exists_nbhd
  obtain ⟨V, hV⟩ : ∃ V : Set (n → Af k) → Submodule ℂ_[p] ((List I → Fn k p n) × (List (Option I) → Fn k p n)), ∀ {T c b}, (c, b) ∈ V T ↔
      (∀ s, s.length = d → b s ∈ SheafSections₂ X S (meet (PadicKroneckerClass.add T U) s) ⊤) ∧ ∀ s, s.length = d + 1 → mv e c s - cob b s ∈ FunctionsZeroModulo X (meet (PadicKroneckerClass.add T U) s) 0 :=
    ⟨fun T => (Submodule.pi {s | s.length = d} fun s => ⟨(SheafSections₂ X S (meet (PadicKroneckerClass.add T U) s) ⊤).1, fun a _ => SheafSections₂.smul (Subring.mem_top a)⟩).comap (.snd _ _ _) ⊓
      (Submodule.pi {s | s.length = d + 1} fun s => ⟨(FunctionsZeroModulo X (meet (PadicKroneckerClass.add T U) s) 0).1, fun a _ => FunctionsZeroModulo.smul a⟩).comap
        (mv e ∘ₗ .fst _ _ _ - coboundaryLinearMap₂ ∘ₗ .snd _ _ _), .rfl⟩
  have anti : Antitone V := fun T T' le ⟨c, b⟩ h => by
    have : ∀ s, meet (PadicKroneckerClass.add T U) s ⊆ meet (PadicKroneckerClass.add T' U) s := fun s x h i m => by cases i; exacts [le (h _ m), h _ m]
    exact hV.2 ((hV.1 h).imp (fun h s l => SheafSections₂.anti (this s) (h s l)) fun h s l => FunctionsZeroModulo.anti (this s) (h s l))
  have bound : ∀ {T c b a}, ST X S T → Z ⊆ T → (c, b) ∈ V T → (∀ s, s.length = d → e (c s) ∈ FunctionsZeroModulo X (T ∩ meet U s) a) →
      ‖z fun s => b (s.map some)‖ ≤ ‖a‖ := fun {T c b a} t le h sm => by
    rw [hV] at h
    obtain ⟨y, y₀, y₁, y₂⟩ := (C.add t le).ex_empty rfl (.inr rfl) (Subring.mem_top a) hd b h.1 fun s l => by
      simpa using sub_mem (mv_mem (FunctionsZeroModulo X · a) FunctionsZeroModulo.anti (s := s) fun t _ => sm t (by omega)) (FunctionsZeroModulo.zero (h.2 s l))
    rw [← sub_zero (z _), ← cyc (fun s => y (s.map some)) y₀ fun s => by simpa using y₁ (s.map some), bd_apply, ← map_sub]
    exact Chain.bound hz fun s l => by
      simpa [cob_map] using And.intro (sub_mem (h.1 (s.map some) (by simpa)).1 (SheafSections₂.cob y₁ _).1) (y₂ (s.map some) (by simpa))
  have ex : ∀ {T c R}, ST X S T → Z ⊆ T → R = Witt p ∨ R = ⊤ → Cyc X U T R d c → ∃ b, (c, b) ∈ V T ∧ ∀ s, b (s.map some) ∈ O X (meet U s) R :=
    fun {T c R} t le hR h => by
    have st := t.inter_meet C.tube
    obtain ⟨b, -, b₁, b₂⟩ := (C.add t le).ex_empty rfl hR R.zero_mem d.add_one_ne_zero (mv e c)
      (fun s l => mv_mem (SheafSections₂ X S · R) SheafSections₂.anti fun t _ => he.mem (st t) hR (h.1 t (by omega))) fun s l => by
        rw [cob_mv]
        exact neg_mem (mv_mem (FunctionsZeroModulo X · 0) FunctionsZeroModulo.anti fun t _ => he.small (st t) (O.cob fun u _ => h.1 u (by omega)) (h.2 t (by omega)))
    exact ⟨b, hV.2 ⟨fun s _ => SheafSections₂.top (b₁ s), b₂⟩, fun s => by simpa using (b₁ (s.map some)).1⟩
  obtain ⟨L, hL⟩ := exists_of_graph ((⨆ T : {T // ST X S T ∧ Z ⊆ T}, V T).map (.prodMap .id (z ∘ₗ .funLeft _ _ (List.map some)))) (by
    rintro ⟨⟨c, b⟩, h, eq⟩
    have : Nonempty {T // ST X S T ∧ Z ⊆ T} := ⟨T₀, t₀, l₀⟩
    obtain ⟨T, h⟩ := (Submodule.mem_iSup_of_directed (fun T : {T // ST X S T ∧ Z ⊆ T} => V T) fun T T' =>
      ⟨⟨_, T.2.1.inter T'.2.1, subset_inter T.2.2 T'.2.2⟩, anti inter_subset_left, anti inter_subset_right⟩).1 h
    obtain ⟨rfl, one⟩ : c = 0 ∧ z (fun s => b (s.map some)) = 1 := Prod.ext_iff.1 eq
    exact absurd (bound (a := 0) T.2.1 T.2.2 h (by simp)) (by simp [one]))
  replace hL : ∀ {T c b}, ST X S T → Z ⊆ T → (c, b) ∈ V T → L c = z fun s => b (s.map some) :=
    fun t le h => hL _ _ ⟨_, Submodule.mem_iSup_of_mem ⟨_, t, le⟩ h, rfl⟩
  refine ⟨L, fun T t le => ⟨fun c a h sm => ?_, fun c h => ?_, fun u h => ?_⟩, fun c m h => ?_⟩
  · obtain ⟨b, hb, -⟩ := ex t le (.inr rfl) h
    rw [hL t le hb]; exact bound t le hb fun s l => he.small (t.inter_meet C.tube s) (h.1 s l) (sm s l)
  · obtain ⟨b, hb, m⟩ := ex t le (.inl rfl) h
    rw [hL t le hb]; exact Chain.witt hz fun s _ => m s
  · rw [hL (b := fun s => -mv e u s) t le (hV.2 ⟨fun s l => neg_mem (mv_mem (SheafSections₂ X S · ⊤) SheafSections₂.anti fun s k =>
      he.mem (t.inter_meet C.tube s) (.inr rfl) (h s (k.trans l))), by simp [cob_neg, cob_mv]⟩)]
    simp [← Pi.zero_def]
  · refine (hL (b := ext₀ c) t₀ l₀ (hV.2 ⟨fun s l => ?_, fun s l => ?_⟩)).trans (by simp) <;> obtain ⟨s, rfl⟩ | no := pure_or s
    · simpa using m s (by simpa using l)
    · simp [ext₀_none _ no]
    · simpa [cob_map] using h s
    have := cob_ext₀ (FunctionsZeroModulo X · 0) FunctionsZeroModulo.anti (c := c - fun t => e (c t)) no fun t _ =>
      he.fix (t₀.inter_meet C.tube t) (SheafSections₂.anti inter_subset_right (m t (by omega)))
    rw [map_sub, Pi.sub_def, cob_sub] at this
    simpa [mv_apply, ext₀_none _ no] using neg_mem this

theorem IsLoc.eq_zero (h : IsLoc X U T d L) (u : List I → Fn k p n) (hc : ∀ s, s.length = d → c s ∈ O X (T ∩ meet U s) ⊤)
    (hu : ∀ s, u s ∈ O X (T ∩ meet U s) ⊤) (e : ∀ s, s.length = d → ∀ x ∈ X.core (T ∩ meet U s), c s x = K.cob (u · x) s) : L c = 0 := by
  have sm : ∀ s, s.length = d → (c - K.cob u) s ∈ FunctionsZeroModulo X (T ∩ meet U s) 0 := fun s l x m => by simp [e s l x m, cob_apply]
  simpa [h.cob u fun s _ => hu s] using h.bound (c - K.cob u) 0 ⟨fun s l => sub_mem (hc s l) (O.cob fun t _ => hu t), fun s l =>
    cob_mem fun t ht _ => FunctionsZeroModulo.anti (inter_subset_inter_right _ (meet_anti ht)) (sm t (by omega))⟩ sm

variable {a : Fin d → Fn k p n} {t t' : I → Fin d → Fn k p n}

variable (X U T R a t) in
structure Inv : Prop where
  mem : ∀ s, ∀ i ∈ s, ∀ j, t i j ∈ O X (T ∩ meet U s) R
  eq : ∀ s, ∀ x ∈ X.core (T ∩ meet U s), ∀ i ∈ s, ∑ j, t i j x * a j x = 1

theorem Inv.anti (h : Inv X U T R a t) (l : T' ⊆ T) : Inv X U T' ⊤ a t :=
  ⟨fun s i m j => O.top (O.anti (inter_subset_inter_left _ l) (h.1 s i m j)), fun s x m => h.2 s x ⟨⟨l m.1.1, m.1.2⟩, m.2⟩⟩

theorem Inv.cyc (h : Inv X U T R a t) (hF : F ∈ O X T R) : Cyc X U T R d fun s => F * cf t s :=
  ⟨fun s _ => mul_mem (O.anti inter_subset_left hF) (cauchyFantappie_mem (h.1 s)), fun s l x m => by
    simp [cob_apply, cob_mul, cauchyFantappie_apply, coboundary_cauchyFantappie_eq_zero (t := (t · · x)) l (h.2 s x m)]⟩

theorem IsLoc.indep (h : IsLoc X U T d L) (u : Inv X U T ⊤ a t) (v : Inv X U T ⊤ a t') (hF : F ∈ O X T ⊤) :
    L (fun s => F * cf t' s) = L fun s => F * cf t s := by
  rw [← sub_eq_zero, ← map_sub]
  refine h.eq_zero (fun s => F * prism .inl .inr (cf (Sum.elim t t')) s) (fun s l => sub_mem ((v.cyc hF).1 s l) ((u.cyc hF).1 s l))
    (fun s => mul_mem (O.anti inter_subset_left hF) (prism_mem fun w hw _ => cauchyFantappie_mem fun i hi => ?_)) fun s l x m => ?_
  · obtain ⟨i, m, rfl | rfl⟩ := hw i hi; exacts [u.1 s i m, v.1 s i m]
  have e := map_prism (Pi.evalAddMonoidHom (fun _ => ℂ_[p]) x) .inl .inr (cf (Sum.elim t t'))
  have : (fun i j => Sum.elim t t' i j x) = Sum.elim (t · · x) (t' · · x) := by ext (i | i) <;> rfl
  simp only [Pi.evalAddMonoidHom_apply] at e
  simp only [Pi.sub_apply, Pi.mul_apply, cob_mul, e, cauchyFantappie_apply, this, coboundary_prism_cauchyFantappie (t := (t · · x)) (t' := (t' · · x)) l (u.2 s x m) (v.2 s x m), mul_sub]

theorem IsLoc.ideal (h : IsLoc X U T d L) (u : Inv X U T ⊤ a t) (hF : F ∈ O X T ⊤) (j) (ha : a j ∈ O X T ⊤) :
    L (fun s => a j * F * cf t s) = 0 := by
  obtain _ | d := d
  · exact j.elim0
  refine h.eq_zero (fun s => F * (-1) ^ j.1 * cf (fun i j' => t i (j.succAbove j')) s) (u.cyc (mul_mem ha hF)).1
    (fun s => mul_mem (mul_mem (O.anti inter_subset_left hF) (pow_mem (neg_mem (one_mem _)) _)) (cauchyFantappie_mem fun i m _ => u.1 s i m _)) fun s l x m => ?_
  simp only [Pi.mul_apply, cob_mul, cauchyFantappie_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
  linear_combination F x * mul_cauchyFantappie_eq_coboundary (t := (t · · x)) l (u.2 s x m) j

theorem cauchyFantappie_vecMul {A : Type} [CommRing A] (t : I → Fin d → A) (C : Matrix (Fin d) (Fin d) A) : cf (t · ᵥ* C) s = C.det * cf t s := by
  unfold cf; split_ifs
  · rw [mul_comm, ← det_mul]; rfl
  · simp

theorem Cov.exists_residue (C : Cov X S U Z) (dis : ∀ i, Disjoint (U i) Z) (hL : ∀ T, ST X S T → Z ⊆ T → IsLoc X U T (dim k n) L) :
    ∃ μ, X.IsResidue Z μ ∧ ∀ T₀ F a, X.IsTube T₀ → Z ⊆ T₀ → F ∈ X.sec ⊤ T₀ → X.IsParam Z a →
      ∃ T ⊆ T₀, ST X S T ∧ Z ⊆ T ∧ ∃ t, Inv X U T ⊤ a t ∧ μ F a = L fun s => F * cf t s := by
  obtain ⟨f, hf⟩ : ∃ f : Filter (n → Af k), f.HasBasis (fun T => X.IsTube T ∧ Z ⊆ T) id :=
    ⟨_, IsBasis.hasBasis ⟨C.exists_nbhd.imp fun _ h => ⟨h.1.1, h.2⟩, fun a b => ⟨_, ⟨a.1.inter b.1, subset_inter a.2 b.2⟩, subset_rfl⟩⟩⟩
  have sub : ∀ {T}, X.IsTube T → Z ⊆ T → ∀ᶠ T' in f.smallSets, T' ⊆ T := fun t l => eventually_smallSets_subset.2 (hf.mem_of_mem ⟨t, l⟩)
  have stalk : ∀ {F R}, F ∈ X.stalk R Z → ∀ᶠ T in f.smallSets, F ∈ O X T R := fun ⟨T, t, l, h⟩ => (sub t l).mono fun _ le => O.anti le (O.of h)
  have near : ∀ {P}, X.Near Z P → ∀ᶠ T in f.smallSets, ∀ x ∈ X.core T, P x := fun ⟨T, t, l, h⟩ => (sub t l).mono fun _ le x m => h x ⟨le m.1, m.2⟩
  have get : ∀ {a R} {P : Set (n → Af k) → Prop}, R = Witt p ∨ R = ⊤ → X.IsParam Z a → (∀ i, a i ∈ X.stalk R Z) → (∀ᶠ T in f.smallSets, P T) →
      ∃ T t, ST X S T ∧ Z ⊆ T ∧ Inv X U T R a t ∧ (∀ s, ∀ x ∈ X.core (T ∩ meet U s), ‖cf t s x‖ ≤ 1) ∧ P T := fun {a R P} hR pa m h => by
    obtain ⟨T₀, t₀, h⟩ := hf.smallSets.eventually_iff.1 (h.and ((near pa.2).and (eventually_all.2 fun i => stalk (m i))))
    obtain ⟨T, le, st, l⟩ := C.shrink t₀.1 t₀.2
    obtain ⟨hP, un, m⟩ := h le
    choose t t₁ t₂ using fun i => (st.inter (C.tube i)).1.exists_sum_eq_one hR (a := a) (fun j => m j _ inter_subset_left (st.inter (C.tube i)).1)
      fun x h => (un x ⟨h.1.1, h.2⟩).imp_right (· (disjoint_left.1 (dis i) h.1.2))
    replace t₂ := fun s x (h : x ∈ X.core (T ∩ meet U s)) i m => t₂ i x ⟨⟨h.1.1, h.1.2 i m⟩, h.2⟩
    refine ⟨T, t, st, l, ⟨fun s i m j => O.anti (inter_subset_inter_right _ fun _ h => h i m) (O.of (t₁ i j)),
      fun s x h i m => (t₂ s x h i m).2⟩, fun s x h => ?_, hP⟩
    rw [cauchyFantappie_apply]; exact cauchyFantappie_mem (S := (NormedField.valuation (K := ℂ_[p])).integer) fun i m => (t₂ s x h i m).1
  have get' := fun {a P} pa => @get a ⊤ P (.inr rfl) pa pa.1
  obtain ⟨μ, hμ⟩ : ∃ μ : Fn k p n → _ → ℂ_[p], ∀ {a R T t F}, X.IsParam Z a → ST X S T → Z ⊆ T → Inv X U T R a t → F ∈ O X T ⊤ →
      μ F a = L fun s => F * cf t s := by
    choose! T t st l inv _ using fun a (pa : X.IsParam Z a) => get' pa (eventually_true _)
    exact ⟨fun F a => L fun s => F * cf (t a) s, fun pa st' l' inv' m => (hL _ ((st _ pa).inter st') (subset_inter (l _ pa) l')).indep
      (inv'.anti inter_subset_right) ((inv _ pa).anti inter_subset_left) (O.anti inter_subset_right m)⟩
  refine ⟨μ, ⟨fun a pa F hF F' hF' c => ?_, fun a pa F hF r hr le => ?_, fun a pa F hF j => ?_, fun a a' pa pa' F hF M hM e => ?_,
    fun a pa m F hF => ?_⟩, fun T₀ F a t₀ l₀ hF pa => ?_⟩
  · obtain ⟨T, t, st, l, inv, -, u, v⟩ := get' pa ((stalk hF).and (stalk hF'))
    rw [hμ pa st l inv u, hμ pa st l inv v, hμ pa st l inv (add_mem (O.smul (Subring.mem_top c) u) v), ← smul_eq_mul c, ← map_smul, ← map_add]
    exact congrArg L (funext fun s => by simp [add_mul])
  · obtain ⟨T, t, st, l, inv, one, u, v⟩ := get' pa ((stalk hF).and (near le))
    rw [hμ pa st l inv u]
    refine norm_le_of_forall hr fun b hb => (hL T st l).bound _ b (inv.cyc u) fun s _ x m => ?_
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (one s x m)).trans ((v x ⟨m.1.1, m.2⟩).trans hb)
  · obtain ⟨T, t, st, l, inv, -, u, v⟩ := get' pa ((stalk hF).and (stalk (pa.1 j)))
    rw [hμ pa st l inv (mul_mem v u), (hL T st l).ideal inv u j v]
  · obtain ⟨T, t, st, l, inv, -, u, e, m⟩ := get' pa' ((stalk hF).and ((near e).and (eventually_all.2 fun i => eventually_all.2 fun j => stalk (hM i j))))
    have inv' : Inv X U T ⊤ a (t · ᵥ* M) := ⟨fun s i h j => sum_mem (t := .univ) fun j' _ => mul_mem (inv.1 s i h j') (O.anti inter_subset_left (m j' j)),
      fun s x h i m => by
        rw [← inv.2 s x h i m]
        simpa only [e x ⟨h.1.1, h.2⟩, dotProduct, Finset.sum_apply, Pi.mul_apply] using (congrFun (dotProduct_mulVec (t i) M a) x).symm⟩
    simp only [hμ pa' st l inv (mul_mem u (det_mem m)), hμ pa st l inv' u, cauchyFantappie_vecMul, mul_assoc]
  · obtain ⟨T, t, st, l, inv, -, u⟩ := get (.inl rfl) pa m (stalk hF)
    rw [hμ pa st l inv (O.top u)]; exact (hL T st l).witt _ (inv.cyc u)
  · obtain ⟨T, t, st, l, inv, -, le⟩ := get' pa (sub t₀ l₀)
    exact ⟨T, le, st, l, t, inv, hμ pa st l inv (O.anti le (O.of hF))⟩

end ArtinSoluble.Z.K.PadicKroneckerClass
