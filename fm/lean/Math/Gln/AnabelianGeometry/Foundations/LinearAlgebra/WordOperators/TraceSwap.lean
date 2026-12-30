import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.SourceStatements
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords

noncomputable section

namespace PadicSections
namespace G
namespace CutProductTraceSwap

open TruncatedWittModel

theorem cutProd_map {M M' : Type} [Monoid M] [Monoid M'] (f : M →* M') (n : ℕ) (Q : Fin (n + 1) → M)
    (k : Fin n → M) (σ : Fin n ≃ Fin n) (ep : M) :
    f (WordOperatorStatements.cutProd n Q k σ ep) = WordOperatorStatements.cutProd n (fun i => f (Q i)) (fun j => f (k j)) σ (f ep) := by
  unfold WordOperatorStatements.cutProd
  have key : ∀ (l : List (Fin n)) (P : M), f (l.foldl (fun P i => Q i.succ * k (σ i) * P) P) =
      l.foldl (fun P i => f (Q i.succ) * f (k (σ i)) * P) (f P) := by
    intro l
    induction l with
    | nil => intro P; rfl
    | cons i t ih => intro P; simp only [List.foldl_cons]; rw [ih, map_mul, map_mul]
  rw [key, map_mul]

theorem cutProd_mem {M : Type} [Monoid M] (S : Submonoid M) (n : ℕ) (Q : Fin (n + 1) → M)
    (k : Fin n → M) (σ : Fin n ≃ Fin n) (ep : M) (hQ : ∀ i, Q i ∈ S) (hk : ∀ j, k j ∈ S)
    (he : ep ∈ S) : WordOperatorStatements.cutProd n Q k σ ep ∈ S := by
  unfold WordOperatorStatements.cutProd
  have key : ∀ (l : List (Fin n)) (P : M), P ∈ S →
      l.foldl (fun P i => Q i.succ * k (σ i) * P) P ∈ S := by
    intro l
    induction l with
    | nil => intro P hP; exact hP
    | cons i t ih =>
      intro P hP
      simp only [List.foldl_cons]
      exact ih _ (S.mul_mem (S.mul_mem (hQ _) (hk _)) hP)
  exact key _ _ (S.mul_mem (hQ 0) he)

theorem cutProd_eq_one_mul_last {M : Type} [Monoid M] (n : ℕ) (Q : Fin (n + 1) → M) (k : Fin n → M)
    (σ : Fin n ≃ Fin n) (ep : M) : WordOperatorStatements.cutProd n Q k σ ep = WordOperatorStatements.cutProd n Q k σ 1 * ep := by
  unfold WordOperatorStatements.cutProd
  have key : ∀ (l : List (Fin n)) (P : M), l.foldl (fun P i => Q i.succ * k (σ i) * P) (P * ep) =
      l.foldl (fun P i => Q i.succ * k (σ i) * P) P * ep := by
    intro l
    induction l with
    | nil => intro P; rfl
    | cons i t ih => intro P; simp only [List.foldl_cons]; rw [← ih]; simp only [mul_assoc]
  rw [mul_one, key]

section tr
variable {R E : Type} [CommRing R] [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E]

def traceEquivalentPairs (S : Submonoid (Module.End R E)) : Submonoid (Module.End R E × Module.End R E) where
  carrier := {ab | ab.1 ∈ S ∧ ab.2 ∈ S ∧
    ∀ Y ∈ S, LinearMap.trace R E (Y * ab.1) = LinearMap.trace R E (Y * ab.2)}
  one_mem' := ⟨S.one_mem, S.one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨ha1, hb1, h1⟩ ⟨ha2, hb2, h2⟩
    refine ⟨S.mul_mem ha1 ha2, S.mul_mem hb1 hb2, fun Y hY => ?_⟩
    show LinearMap.trace R E (Y * (a1 * a2)) = LinearMap.trace R E (Y * (b1 * b2))
    calc LinearMap.trace R E (Y * (a1 * a2)) = LinearMap.trace R E ((Y * a1) * a2) := by
          rw [mul_assoc]
      _ = LinearMap.trace R E ((Y * a1) * b2) := h2 _ (S.mul_mem hY ha1)
      _ = LinearMap.trace R E ((b2 * Y) * a1) := by rw [LinearMap.trace_mul_comm, mul_assoc]
      _ = LinearMap.trace R E ((b2 * Y) * b1) := h1 _ (S.mul_mem hb2 hY)
      _ = LinearMap.trace R E (Y * (b1 * b2)) := by
          rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc]

omit [Module.Free R E] [Module.Finite R E] in
theorem tr_e (e P : Module.End R E) (hP : P * e = P) (n : ℕ) :
    LinearMap.trace R E ((e * P) ^ (n + 1)) = LinearMap.trace R E (P ^ (n + 1)) := by
  have hPn : ∀ k : ℕ, P ^ (k + 1) * e = P ^ (k + 1) := by
    intro k; rw [pow_succ, mul_assoc, hP]
  have hpow : ∀ k : ℕ, (e * P) ^ (k + 1) = e * P ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, mul_assoc, ← mul_assoc (P ^ (k + 1)), hPn, ← pow_succ]
  rw [hpow, LinearMap.trace_mul_comm, hPn]

end tr

theorem restrict_pow_apply {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (L : Submodule R M) (T : Module.End R M) (h : ∀ x ∈ L, T x ∈ L) (n : ℕ) (x : L) :
    (((T.restrict h) ^ n) x : M) = (T ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_apply, pow_succ', Module.End.mul_apply]
    simp only
    rw [ih]


section words
variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def restrictedWordOperator (Md : Model W p Sg) (hA : Md.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) : Module.End (PowerQuotientRing W p κ) (Md.L κ) :=
  (Md.ModelWordOperator κ u).restrict (WordOperatorAppend.tw_mem Md hA κ u)

theorem restrictedWordOperator_append (Md : Model W p Sg) (hA : Md.IsNonemptyWordModel) (κ : ℕ) (u v : List Sg) :
    restrictedWordOperator Md hA κ (u ++ v) = restrictedWordOperator Md hA κ v * restrictedWordOperator Md hA κ u := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  show Md.ModelWordOperator κ (u ++ v) x = Md.ModelWordOperator κ v (Md.ModelWordOperator κ u x)
  rw [WordOperatorAppend.tw_append]; rfl

theorem restrictedWordOperator_eq_of_coe (Md : Model W p Sg) (hA : Md.IsNonemptyWordModel) (κ : ℕ) (u : List Sg)
    (F : Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) (h : ∀ x : Md.L κ, (F x : Md.A κ) = Md.ModelWordOperator κ u x) :
    restrictedWordOperator Md hA κ u = F := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  rw [h x]; rfl

def wS (Md : Model W p Sg) (hA : Md.IsNonemptyWordModel) (κ : ℕ) : Submonoid (Module.End (PowerQuotientRing W p κ) (Md.L κ)) where
  carrier := {f | ∃ u : List Sg, f = restrictedWordOperator Md hA κ u}
  one_mem' := ⟨[], by apply LinearMap.ext; intro x; apply Subtype.ext; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨b ++ a, (restrictedWordOperator_append Md hA κ b a).symm⟩

theorem fold_word (Md : Model W p Sg) (hA : Md.IsNonemptyWordModel) (κ : ℕ) {D ι : Type} (f : Sg → D)
    (a b : ι → List D) (A B : ι → Module.End (PowerQuotientRing W p κ) (Md.L κ))
    (hA' : ∀ i (u : List Sg), u.map f = a i → restrictedWordOperator Md hA κ u = A i)
    (hB' : ∀ i (u : List Sg), u.map f = b i → restrictedWordOperator Md hA κ u = B i) :
    ∀ (is : List ι) (u : List Sg) (x : List D) (P0 : Module.End (PowerQuotientRing W p κ) (Md.L κ)),
      u.map f = x ++ (is.map fun i => a i ++ b i).flatten →
      (∀ u0 : List Sg, u0.map f = x → restrictedWordOperator Md hA κ u0 = P0) →
      restrictedWordOperator Md hA κ u = is.foldl (fun P i => B i * A i * P) P0 := by
  intro is
  induction is with
  | nil =>
    intro u x P0 h hx
    simp only [List.map_nil, List.flatten_nil, List.append_nil] at h
    exact hx u h
  | cons i t ih =>
    intro u x P0 h hx
    simp only [List.map_cons, List.flatten_cons, List.foldl_cons] at h ⊢
    refine ih u (x ++ a i ++ b i) _ (by rw [h]; simp only [List.append_assoc]) ?_
    intro u0 h0
    obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 h0
    obtain ⟨l3, l4, rfl, h3, h4⟩ := List.map_eq_append_iff.1 h1
    rw [restrictedWordOperator_append, restrictedWordOperator_append, hx _ h3, hA' i _ h4, hB' i _ h2, mul_assoc]

theorem ex_pre {α β : Type} (f : α → β) (u : List α) (y : List β) (h : y <:+: u.map f) :
    ∃ u' : List α, u'.map f = y := by
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨l1, l2, -, h1, -⟩ := List.map_eq_append_iff.1 hst.symm
  obtain ⟨-, l4, -, -, h4⟩ := List.map_eq_append_iff.1 h1
  exact ⟨l4, h4⟩

end words

end CutProductTraceSwap
end G
end PadicSections

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet CutProductTraceSwap

theorem trace_power_swap_holds : TracePowerSwap := by
  intro p _ K _ X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK c0 e ep ev exponentialPolynomialValue hMD c ej ejv hCD
    ka wep wj hwep hwj l kk kv g gv hcut u hu m' hm' hst
  obtain ⟨-, -, hepA⟩ := hwep
  obtain ⟨-, -, -, -, hejA⟩ := hwj
  obtain ⟨σ, rd, Q, Qv, hl, hQ, hV, hg, -⟩ := hcut
  have := (h1.1 ka).1
  have := (h1.1 ka).2.1
  let f : LetterTuple X → Idx X.J X.t → ℕ := fun a idx => (a idx).val
  have hu' : u.map f = l := hu
  have hQw : ∀ i (u0 : List (LetterTuple X)), u0.map f = rd i → restrictedWordOperator Md h1 ka u0 = Q i ka :=
    fun i u0 h0 => restrictedWordOperator_eq_of_coe Md h1 ka u0 _ (hQ i u0 h0 ka le_rfl).1
  have hEw : ∀ j (u0 : List (LetterTuple X)), u0.map f = wj j → restrictedWordOperator Md h1 ka u0 = ej j ka :=
    fun j u0 h0 => restrictedWordOperator_eq_of_coe Md h1 ka u0 _ (hejA j u0 h0 ka le_rfl).1
  have hPw : ∀ u0 : List (LetterTuple X), u0.map f = wep → restrictedWordOperator Md h1 ka u0 = ep ka :=
    fun u0 h0 => restrictedWordOperator_eq_of_coe Md h1 ka u0 _ (hepA u0 h0 ka le_rfl).1
  have hwu : restrictedWordOperator Md h1 ka u = cutProd X.J (fun i => Q i ka) (fun j => ej j ka) σ (ep ka) := by
    unfold cutProd
    refine fold_word Md h1 ka f (fun i => wj (σ i)) (fun i => rd i.succ) (fun i => ej (σ i) ka)
      (fun i => Q i.succ ka) (fun i u0 h0 => hEw _ u0 h0) (fun i u0 h0 => hQw _ u0 h0)
      (List.finRange X.J) u (wep ++ rd 0) _ ?_ ?_
    · rw [hu', hl, List.ofFn_eq_map]
    · intro u0 h0
      obtain ⟨l1, l2, rfl, h1', h2'⟩ := List.map_eq_append_iff.1 h0
      rw [restrictedWordOperator_append, hPw _ h1', hQw _ _ h2']
  have hSQ : ∀ i, Q i ka ∈ wS Md h1 ka := by
    intro i
    have hinf : rd i <:+: u.map f := by
      rw [hu', hl]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact ⟨wep, _, rfl⟩
      · have a1 : rd j.succ <:+: wj (σ j) ++ rd j.succ := ⟨wj (σ j), [], by simp⟩
        have a2 : wj (σ j) ++ rd j.succ <:+:
            (List.ofFn fun i : Fin X.J => wj (σ i) ++ rd i.succ).flatten :=
          List.infix_of_mem_flatten (List.mem_ofFn.2 ⟨j, rfl⟩)
        have a3 : (List.ofFn fun i : Fin X.J => wj (σ i) ++ rd i.succ).flatten <:+:
            wep ++ rd 0 ++ (List.ofFn fun i : Fin X.J => wj (σ i) ++ rd i.succ).flatten :=
          ⟨wep ++ rd 0, [], by simp⟩
        exact a1.trans (a2.trans a3)
    obtain ⟨u0, h0⟩ := ex_pre f u _ hinf
    exact ⟨u0, (hQw i u0 h0).symm⟩
  have hSk : ∀ j, kk j ka ∈ wS Md h1 ka := by
    intro j
    obtain ⟨w, -, -, hw⟩ := (hV j).1 ka
    exact ⟨w, (restrictedWordOperator_eq_of_coe Md h1 ka w _ (hw ka le_rfl).1).symm⟩
  have hSe : ∀ j, ej j ka ∈ wS Md h1 ka := by
    intro j
    obtain ⟨w, -, -, hw⟩ := (hCD j).1 ka
    exact ⟨w, (restrictedWordOperator_eq_of_coe Md h1 ka w _ (hw ka le_rfl).1).symm⟩
  have hSep : ep ka ∈ wS Md h1 ka := by
    obtain ⟨w, -, -, hw⟩ := hMD.2.1 ka
    exact ⟨w, (restrictedWordOperator_eq_of_coe Md h1 ka w _ (hw ka le_rfl).1).symm⟩
  have hPP : cutProd X.J (fun i => (Q i ka, Q i ka)) (fun j => (kk j ka, ej j ka)) σ (ep ka, ep ka) ∈
      traceEquivalentPairs (wS Md h1 ka) := by
    refine cutProd_mem _ _ _ _ _ _ (fun i => ⟨hSQ i, hSQ i, fun _ _ => rfl⟩) (fun j => ?_)
      ⟨hSep, hSep, fun _ _ => rfl⟩
    refine ⟨hSk j, hSe j, fun Y hY => ?_⟩
    obtain ⟨w, rfl⟩ := hY
    exact (hV j).2.2.2 w ka (WordOperatorAppend.tw_mem Md h1 ka w)
  have hP1 := cutProd_map (MonoidHom.fst _ _) X.J (fun i => (Q i ka, Q i ka))
    (fun j => (kk j ka, ej j ka)) σ (ep ka, ep ka)
  have hP2 := cutProd_map (MonoidHom.snd _ _) X.J (fun i => (Q i ka, Q i ka))
    (fun j => (kk j ka, ej j ka)) σ (ep ka, ep ka)
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at hP1 hP2
  have hepe : ep ka * e ka = ep ka := by
    have h := hMD.2.2.1 ka
    calc ep ka * e ka = (e ka * ep ka * e ka) * e ka := by rw [h.2]
      _ = e ka * ep ka * (e ka * e ka) := by simp only [mul_assoc]
      _ = ep ka := by rw [h.1, h.2]
  have hPe : cutProd X.J (fun i => Q i ka) (fun j => kk j ka) σ (ep ka) * e ka =
      cutProd X.J (fun i => Q i ka) (fun j => kk j ka) σ (ep ka) := by
    rw [cutProd_eq_one_mul_last, mul_assoc, hepe]
  obtain ⟨n, rfl⟩ : ∃ n, m' = n + 1 := ⟨m' - 1, by omega⟩
  have hL : (Md.ModelWordOperator ka u ^ (n + 1)).restrict hst = (restrictedWordOperator Md h1 ka u) ^ (n + 1) := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    show _ = ((((Md.ModelWordOperator ka u).restrict (WordOperatorAppend.tw_mem Md h1 ka u)) ^ (n + 1)) x : Md.A ka)
    rw [restrict_pow_apply]; rfl
  rw [hL, hwu, hg ka, tr_e _ _ hPe n]
  have hpow := (traceEquivalentPairs (wS Md h1 ka)).pow_mem hPP (n + 1)
  have htr := hpow.2.2 1 (wS Md h1 ka).one_mem
  simp only [one_mul, Prod.pow_fst, Prod.pow_snd, hP1, hP2] at htr
  exact htr.symm

end WordOperatorStatements
end G
end PadicSections
