import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PadicKroneckerClass.ExcisionResidue
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PadicKroneckerClass.Boundary
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology.TubeDescent
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
namespace ArtinSoluble.Z.K.PadicKroneckerClass
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' n'' I I' : Type} [Fintype n] [Fintype n']
  [Fintype n''] {S : Smoothing k n} {U : I → Set (n → Af k)} {T T' Z : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]}
  {R : Subring ℂ_[p]} {r : ℕ}
variable {d : ℕ} {s : List I} {c : List I → Fn k p n} {B N : Type} [AddCommGroup B] [AddCommGroup N] [Module ℂ N]

def AllEx (P Q : List I → AddSubgroup B) : Prop :=
  ∀ c : List I → B, (∀ s, c s ∈ P s) → (∀ s, cob c s ∈ Q s) → ∃ b : List I → B, ∀ s, b s ∈ P s ∧ c s - cob b s ∈ Q s

theorem AllEx.step {P Q : List I → AddSubgroup B} (h : AllEx P Q) (z y : List I' → List I → B) (t) (hz : ∀ s, z t s ∈ P s ∧ tot z t s ∈ Q s)
    (hy : ∀ u ⊆ t, u.length + 1 = t.length → ∀ s, y u s ∈ P s ∧ z u s - (cob y u s + (-1 : ℤ) ^ u.length • cob (y u) s) ∈ Q s) :
    ∃ a : List I → B, ∀ s, a s ∈ P s ∧ z t s - (cob y t s + (-1 : ℤ) ^ t.length • cob a s) ∈ Q s := by
  simp only [cob_apply y] at hy ⊢
  obtain ⟨b, hb⟩ := h (fun s => z t s - cob (y · s) t) (fun s => sub_mem (hz s).1 (cob_mem fun u le l => (hy u le l s).1)) fun s => by
    rw [cob_obstruction]; exact zsmul_mem (sub_mem (hz s).2 (cob_mem fun u le l => (hy u le l s).2)) _
  exact ⟨fun s => (-1 : ℤ) ^ t.length • b s, fun s => ⟨zsmul_mem (hb s).1 _, by simpa [cob_smul, smul_smul, ← mul_pow, sub_sub] using (hb s).2⟩⟩

theorem Cov.exactAt (C : Cov X S U Z) (t : X.IsTube T) (dis : T ⊆ Zᶜ) (r) :
    ExactAt (fun s => X.sec ⊤ (T ∩ meet U s)) (fun s => FunctionsZeroModulo X (T ∩ meet U s) 0) r :=
  CMTypeData.exactAt_affine (.inr rfl) t (fun i => (C.tube i).1) (C.cover.imp fun _ => dis.trans) (Subring.zero_mem _) r

theorem Cov.allEx (C : Cov X S U Z) (t : ST X S T) (dis : T ⊆ Zᶜ) :
    AllEx (fun s => (O X (T ∩ meet U s) ⊤).toAddSubgroup) fun s => FunctionsZeroModulo X (T ∩ meet U s) 0 := fun c m z => by
  choose b b₁ b₂ using fun r => C.exactAt t.1 dis r c (fun s _ => O.sec (m s) (t.inter_meet C.tube s).1) fun s _ => z s
  exact ⟨fun s => b (s.length + 1) s, fun s => ⟨O.of (b₁ _ s rfl), by
    rw [cob_congr (c' := b s.length) fun t _ l => by rw [l]]; exact b₂ _ s rfl⟩⟩

theorem meet_subset_compl_of_disjoint (dis : ∀ i, Disjoint (U i) Z) (ne : s ≠ []) : meet U s ⊆ Zᶜ := fun _ h => disjoint_left.1 (dis _) (h _ (s.head_mem ne))

theorem IsLoc.refine {L} (hL : IsLoc X U T d L) (f : I' → I) (C : Cov X S (fun i => U (f i)) Z) (hU : ∀ i, ST X S (U i))
    (dis : ∀ i, Disjoint (U i) Z) (st : ST X S T) (h : Cyc X U T ⊤ d c) (u : List I' → Fn k p n)
    (hu : ∀ s, s.length + 1 = d → u s ∈ O X (T ∩ meet (fun i => U (f i)) s) ⊤)
    (e : ∀ s : List I', s.length = d → c (s.map f) - K.cob u s ∈ FunctionsZeroModulo X (T ∩ meet (fun i => U (f i)) s) 0) : L c = 0 := by
  have cut {I : Type} (u : List I → Fn k p n) (d s) :
      K.cob (fun s => if s.length + 1 = d then u s else 0) s = if s.length = d then K.cob u s else 0 := by
    split_ifs with l
    exacts [cob_congr fun _ _ k => if_pos (k.trans l), (cob_congr fun _ _ k => if_neg (k.trans_ne l)).trans cob_zero]
  obtain ⟨c', hc⟩ : ∃ c' : List I → Fn k p n, c' = fun s => if s.length + 1 = d + 1 then c s else 0 := ⟨_, rfl⟩
  have cyc (s) : c' s ∈ O X (T ∩ meet U s) ⊤ ∧ K.cob c' s ∈ FunctionsZeroModulo X (T ∩ meet U s) 0 := by
    rw [hc, cut]; simpa [ite_mem] using And.intro (h.1 s) (h.2 s)
  obtain ⟨y, -, -, hy⟩ := exists_rec (Γ := (⊥ : Subgroup (Equiv.Perm I))) (V := I) (A := List I' → Fn k p n) (act := fun _ => .id _)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => rfl) (fun t b a => ∀ s, a s ∈ O X (T ∩ meet U t ∩ meet (fun i => U (f i)) s) ⊤ ∧
      c' (t ++ s.map f) - (b s + (-1 : ℤ) ^ t.length • K.cob a s) ∈ FunctionsZeroModulo X (T ∩ meet U t ∩ meet (fun i => U (f i)) s) 0)
    (fun γ t b a => by simp only [Subsingleton.elim γ 1, one_smul, List.map_id']; exact id)
    (fun s => if s.length + 1 = d then u s else 0) (fun _ => rfl)
    (fun s => ⟨by simpa [ite_mem] using hu s, by by_cases l : s.length = d <;> simp [hc, cut, l, e]⟩) fun t ne y ih => by
      refine (C.allEx (st.inter (st_meet (s := t) hU (by simpa))) fun x m => meet_subset_compl_of_disjoint dis ne m.2).step (fun t s => c' (t ++ s.map f)) y t
        (fun s => ?_) fun v le l s => ?_
      · rw [tot_append, ← meet_map f, inter_assoc, ← show meet U (t ++ s.map f) = meet U t ∩ meet U (s.map f) from Set.ext fun _ => List.forall_mem_append]
        exact cyc _
      have := inter_subset_inter_left (meet (fun i => U (f i)) s) (inter_subset_inter_right T (meet_anti (U := U) le))
      exact (ih v l s).imp (O.anti this) (FunctionsZeroModulo.anti this)
  refine hL.eq_zero (y · []) h.1 (fun t => by simpa using (hy t []).1) fun t l => ?_
  simpa [mem_small_zero_iff, hc, l, cob_apply, sub_eq_zero] using (hy t []).2

variable (X N) in
def Par (P : AddSubgroup (Fn k p n)) : AddSubgroup (N →ₛₗ[X.ι] Fn k p n) where
  carrier := {b | ∀ α, b α ∈ P}
  zero_mem' _ := P.zero_mem
  add_mem' a b α := P.add_mem (a α) (b α)
  neg_mem' a α := P.neg_mem (a α)

theorem cob_par [Module ℂ_[p] B] (c : List I → N →ₛₗ[X.ι] B) (s α) : cob c s α = cob (c · α) s := map_cob (LinearMap.evalAddMonoidHom α) c s

theorem Cov.allEx_par (C : Cov X S U Z) (t : ST X S T) (dis : T ⊆ Zᶜ) :
    AllEx (fun s => Par X N (SheafSections₂ X S (T ∩ meet U s) ⊤)) fun s => Par X N (FunctionsZeroModulo X (T ∩ meet U s) 0) := fun c m z => by
  obtain ⟨e, he⟩ := exists_proj C.good
  have st := t.inter_meet C.tube
  obtain ⟨_, sm⟩ : ∃ _ : Module ℂ (List I → Fn k p n), ∀ (a : ℂ) (b : List I → Fn k p n), a • b = fun s => X.ι a • b s :=
    ⟨.compHom _ X.ι, fun _ _ => rfl⟩
  obtain ⟨b, hb⟩ := exists_linear_choice (R := ℂ) (fun α (b : List I → Fn k p n) =>
      ∀ s, b s ∈ SheafSections₂ X S (T ∩ meet U s) ⊤ ∧ c s α - cob b s ∈ FunctionsZeroModulo X (T ∩ meet U s) 0)
    (fun _ b _ b' u v s => ⟨add_mem (u s).1 (v s).1, by rw [Pi.add_def b, cob_add, map_add, add_sub_add_comm]; exact add_mem (u s).2 (v s).2⟩)
    (fun a _ b u s => by rw [sm, cob_smul, map_smulₛₗ, ← smul_sub]; exact (u s).imp (SheafSections₂.smul (Subring.mem_top _)) (FunctionsZeroModulo.smul _)) fun α => by
      obtain ⟨b, hb⟩ := C.allEx t dis (c · α) (fun s => (m s α).1) fun s => cob_par c s α ▸ z s α
      refine ⟨fun s => e (b s), fun s => ⟨he.mem (st s) (.inr rfl) (hb s).1, ?_⟩⟩
      simpa [map_cob] using add_mem (he.fix (st s) (m s α)) (he.small (st s) (sub_mem (m s α).1 (O.cob fun t _ => (hb t).1)) (hb s).2)
  exact ⟨fun s => ⟨⟨(b · s), by simp⟩, fun a α => by simp only [map_smul, sm]⟩, fun s => ⟨fun α => (hb α s).1, fun α => by
    rw [LinearMap.sub_apply, cob_par]; exact (hb α s).2⟩⟩

variable [DecidableEq n] {G : Config k n} [MulAction G.Γ I] [MulAction G.Γ I'] {ρ : Representation ℂ G.Γ N}

variable (ρ) in
def tw (γ : G.Γ) : (N →ₛₗ[X.ι] Fn k p n) →+ N →ₛₗ[X.ι] Fn k p n :=
  .mk' (fun b => (LinearMap.funLeft ℂ_[p] ℂ_[p] (mp (G.ρ γ⁻¹).val)).comp (b.comp (ρ γ⁻¹))) fun _ _ => rfl
@[simp] theorem tw_apply (γ) (b : N →ₛₗ[X.ι] Fn k p n) (α x) : tw ρ γ b α x = b (ρ γ⁻¹ α) (mp (G.ρ γ⁻¹).val x) := rfl

theorem IsEquivariantTubeCover.meet_smul (C : IsEquivariantTubeCover X S U Z G) (γ : G.Γ) {x} : mp (G.ρ γ).val x ∈ meet U (s.map (γ • ·)) ↔ x ∈ meet U s :=
  List.forall_mem_map.trans (forall₂_congr fun i _ => ⟨fun h => by simpa [← mp_mul] using C.smul γ⁻¹ _ _ h, C.smul γ i x⟩)

theorem IsEquivariantTubeCover.exists_double {U' : I' → _} (C : IsEquivariantTubeCover X S U Z G) (C' : IsEquivariantTubeCover X S U' Z G) (free : ∀ (γ : G.Γ) (i : I), γ • i = i → γ = 1)
    {c : List I' → N →ₛₗ[X.ι] Fn k p n} (eqv : Eqv (tw ρ) c) (nil : c [] = 0)
    (h : ∀ s, c s ∈ Par X N (SheafSections₂ X S (meet U' s) ⊤) ∧ cob c s ∈ Par X N (FunctionsZeroModulo X (meet U' s) 0)) :
    ∃ y : List I → _, y [] = c ∧ (∀ (γ : G.Γ) (t : List I) (s : List I'), y (t.map (γ • ·)) (s.map (γ • ·)) = tw ρ γ (y t s)) ∧
      ∀ t s, y t s ∈ Par X N (SheafSections₂ X S (meet U t ∩ meet U' s) ⊤) ∧ tot y t s ∈ Par X N (FunctionsZeroModulo X (meet U t ∩ meet U' s) 0) := by
  obtain ⟨act, ha⟩ : ∃ act : G.Γ → (List I' → N →ₛₗ[X.ι] Fn k p n) →+ List I' → N →ₛₗ[X.ι] Fn k p n, ∀ γ a,
    act γ a = fun s => tw ρ γ (a (s.map (γ⁻¹ • ·))) := ⟨fun γ => .mk' (fun a s => tw ρ γ (a (s.map (γ⁻¹ • ·)))) fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨y, e, y0, hy⟩ := exists_rec (act := act) free (fun _ _ _ => by ext; simp [ha, mp_mul, mul_smul, Function.comp_def, -coe_units_inv])
    (fun t b a => (t = [] → a [] = 0) ∧ ∀ s, a s ∈ Par X N (SheafSections₂ X S (meet U t ∩ meet U' s) ⊤) ∧
      0 - (b s + (-1 : ℤ) ^ t.length • cob a s) ∈ Par X N (FunctionsZeroModulo X (meet U t ∩ meet U' s) 0))
    (fun γ t b a H => ⟨fun e => by simp [ha, H.1 (by simpa using e)], fun s => by
      have le : ∀ x ∈ meet U (t.map (γ • ·)) ∩ meet U' s, mp (G.ρ γ⁻¹).val x ∈ meet U t ∩ meet U' (s.map (γ⁻¹ • ·)) := fun x m =>
        ⟨by simpa [Function.comp_def] using (C.meet_smul γ⁻¹).2 m.1, (C'.meet_smul γ⁻¹).2 m.2⟩
      obtain ⟨u, v⟩ := H.2 (s.map (γ⁻¹ • ·))
      simp only [ha, ← map_cob, ← cob_map, ← map_zsmul, ← map_add, zero_sub, neg_mem_iff, List.length_map] at v ⊢
      refine ⟨fun α => ?_, fun α => FunctionsZeroModulo.comap le (v _)⟩
      have := fun t => SheafSections₂.comap (inj_gl (G.ρ γ⁻¹)) t le (u (ρ γ⁻¹ α))
      rw [C.comap] at this
      obtain ne | rfl := ne_or_eq t []
      · exact this ((st_meet C.tube (by simpa)).inter_meet C'.tube _).1
      obtain ne | rfl := ne_or_eq s []
      · exact this (by rw [meet_nil, univ_inter]; exact (st_meet C'.tube (by simpa)).1)
      simp [H.1 rfl]⟩) c (fun γ => by simp [ha, ← eqv γ, Function.comp_def]) ⟨fun _ => nil, by simpa using h⟩ fun t ne y ih => by
      refine ((C'.allEx_par (st_meet (s := t) C.tube (by simpa)) (meet_subset_compl_of_disjoint C.dis ne)).step (fun _ _ => 0) y t (by simp [tot])
        fun u le l s => ?_).imp fun a h => ⟨(ne · |>.elim), h⟩
      have := inter_subset_inter_left (meet U' s) (meet_anti (U := U) le)
      exact ((ih u l).2 s).imp (fun h α => SheafSections₂.anti this (h α)) fun h α => FunctionsZeroModulo.anti this (h α)
  exact ⟨y, y0, fun γ t s => by simp [e γ, ha, Function.comp_def], fun t s => by
    simpa only [zero_sub, neg_mem_iff, tot, cob_apply y] using (hy t).2 s⟩

theorem IsEquivariantTubeCover.exists_ext (C : IsEquivariantTubeCover X S U Z G) {f : I' → I} (C' : IsEquivariantTubeCover X S (fun i => U (f i)) Z G) (hf : ∀ (γ : G.Γ) i, f (γ • i) = γ • f i)
    (free : ∀ (γ : G.Γ) (i : I), γ • i = i → γ = 1) {c : List I' → N →ₛₗ[X.ι] Fn k p n} (eqv : Eqv (tw ρ) c) (nil : c [] = 0)
    (h : ∀ s, c s ∈ Par X N (SheafSections₂ X S (meet (fun i => U (f i)) s) ⊤) ∧ cob c s ∈ Par X N (FunctionsZeroModulo X (meet (fun i => U (f i)) s) 0)) :
    ∃ (b : List I → N →ₛₗ[X.ι] Fn k p n) (e : List I' → N →ₛₗ[X.ι] Fn k p n), Eqv (tw ρ) b ∧ Eqv (tw ρ) e ∧ b [] = 0 ∧ e [] = 0 ∧ ∀ α,
      (∀ t, b t α ∈ SheafSections₂ X S (meet U t) ⊤) ∧ (∀ t, cob (b · α) t ∈ FunctionsZeroModulo X (meet U t) 0) ∧ (∀ s, e s α ∈ O X (meet (fun i => U (f i)) s) ⊤) ∧
      ∀ s, ∀ x ∈ X.core (meet (fun i => U (f i)) s), cob (e · α x) s = c s α x - b (s.map f) α x := by
  obtain ⟨y, rfl, e, hy⟩ := C.exists_double C' free eqv nil h
  have le : ∀ {s u : List I'} {t}, t ⊆ s.map f → u ⊆ s → meet (fun i => U (f i)) s ⊆ meet U t ∩ meet (fun i => U (f i)) u :=
    fun a b => subset_inter ((meet_map f _).ge.trans (meet_anti a)) (meet_anti b)
  refine ⟨(y · []), aw f y, fun γ t => e γ t [], fun γ s => by rw [alexanderWhitney_map f y s (g' := (γ • ·)) (hf γ), map_alexanderWhitney₃]; simp only [e], nil, rfl, fun α =>
    ⟨fun t => by simpa using (hy t []).1 α, fun t => by simpa [tot, cob_par] using (hy t []).2 α, fun s => ?_, fun s x m => ?_⟩⟩
  · exact (alexanderWhitney_mem (S := Par X N _) (b := y) (s := s) (fun t a u b α => SheafSections₂.anti (le a b) ((hy t u).1 α)) α).1
  have := mem_small_zero_iff.1 (alexanderWhitney_mem (S := Par X N _) (b := tot y) (s := s) (fun t a u b α => FunctionsZeroModulo.anti (le a b) ((hy t u).2 α)) α) x m
  simpa [cob_par, cob_apply, this] using congr($(coboundary_alexanderWhitney f y s) α x)

theorem IsLoc.of_symbol {L} (hL : IsLoc X U T d L) (f : I' → I) (C : Cov X S (fun i => U (f i)) Z) (hU : ∀ i, ST X S (U i))
    (dis : ∀ i, Disjoint (U i) Z) (st : ST X S T) (le : T ⊆ T') (hF : F ∈ X.sec ⊤ T') {a : Fin d → _} {t} (inv : Inv X U T ⊤ a t)
    (c₁ : ∀ t, c t ∈ SheafSections₂ X S (meet U t) ⊤) (c₂ : ∀ t, K.cob c t ∈ FunctionsZeroModulo X (meet U t) 0) {b e : List I' → Fn k p n}
    (e₁ : ∀ s, e s ∈ O X (meet (fun i => U (f i)) s) ⊤)
    (e₂ : ∀ s, s.length = d → ∀ x ∈ X.core (meet (fun i => U (f i)) s), K.cob (e · x) s = b s x - c (s.map f) x)
    (sym : HasSymbol (fun s => X.sec ⊤ (T' ∩ meet (fun i => U (f i)) s)) (fun s => X.core (T' ∩ meet (fun i => U (f i)) s)) b F a) :
    L c = L fun s => F * cf t s := by
  have m := O.anti le (O.of hF)
  obtain ⟨u, u₁, u₂⟩ := HasSymbol.change (S := fun s => O X (T ∩ meet (fun i => U (f i)) s) ⊤) (U := fun s => X.core (T ∩ meet (fun i => U (f i)) s))
    (fun _ _ h _ => O.anti (inter_subset_inter_right _ (meet_anti h))) (fun _ _ h x m => ⟨⟨m.1.1, meet_anti h m.1.2⟩, m.2⟩)
    (sym.mono (fun _ _ h => O.anti (inter_subset_inter_left _ le) (O.of h)) fun _ _ m => ⟨⟨le m.1.1, m.1.2⟩, m.2⟩)
    (O.anti inter_subset_left m) (t := fun i => t (f i)) (fun i => by simpa using inv.1 [f i]) fun i => by simpa using inv.2 [f i]
  rw [← sub_eq_zero, ← map_sub]
  refine hL.refine f C hU dis st ⟨fun s l => sub_mem (O.anti inter_subset_right (c₁ s).1) ((inv.cyc m).1 s l), fun s l => ?_⟩
    (fun s => u s - e s) (fun s l => sub_mem (u₁ s l) (O.anti inter_subset_right (e₁ s))) fun s l => mem_small_zero_iff.2 fun x h => ?_
  · rw [Pi.sub_def, cob_sub]; exact sub_mem (FunctionsZeroModulo.anti inter_subset_right (c₂ s)) ((inv.cyc m).2 s l)
  · simp only [Pi.sub_apply, Pi.mul_apply, cob_sub, cob_apply, cauchyFantappie_map, cauchyFantappie_apply, e₂ s l x ⟨h.1.2, h.2⟩, u₂ s l x h]; ring

end ArtinSoluble.Z.K.PadicKroneckerClass
