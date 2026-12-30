import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.GermCharts
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.Place
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps

namespace ArthurParameters.Carrier.Germs
open RamanujanBound Variety
variable {k Z R : Type} [Field k] [CommRing R] [Algebra k R]

theorem existsUnique_extension {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B) (ψ : A →ₐ[k] R)
    (ker : ∀ a, f a = 0 → ψ a = 0) (onto : ∀ b, ∃ K : Ideal A, K.map ψ = ⊤ ∧ ∀ s ∈ K, ∃ a, f s * b = f a) : ∃! φ : B →ₐ[k] R, ∀ a, φ (f a) = ψ a := by
  have congr {a b} (e : f a = f b) : ψ a = ψ b := by simpa [sub_eq_zero, e] using ker (a - b)
  have cancel {K : Ideal A} (top : K.map ψ = ⊤) {x y} (h : ∀ s ∈ K, ψ s * x = ψ s * y) : x = y := by
    simpa using (Ideal.map_le_iff_le_comap (K := LinearMap.eqLocus (.toSpanSingleton R R x) (LinearMap.toSpanSingleton R R y))).2 h (top.ge (x := 1) trivial)
  let G (b : B) (r : R) := ∀ s a, f s * b = f a → ψ s * r = ψ a
  have unique (b x y) (u : G b x) (v : G b y) : x = y :=
    let ⟨_, top, h⟩ := onto b; cancel top fun s m => (h s m).elim fun a e => (u s a e).trans (v s a e).symm
  have base (a) : G (f a) (ψ a) := fun s b e => by simpa using congr ((map_mul ..).trans e)
  obtain ⟨φ, h⟩ := exists_algHom (k := k) G (fun b => by
      obtain ⟨K, top, h⟩ := onto b
      suffices ∀ x ∈ K.map ψ, ∃ r, ∀ s a, f s * b = f a → ψ s * r = x * ψ a by simpa using this 1 (top.ge trivial)
      intro x m
      induction m using Submodule.span_induction with
      | mem x m =>
        obtain ⟨t, m, rfl⟩ := m
        obtain ⟨c, e⟩ := h t m
        exact ⟨ψ c, fun s a e' => by simpa using congr (a := s * c) (b := t * a) (by simp [← e, ← e', mul_left_comm])⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ u v => exact ⟨u.choose + v.choose, fun s a e => by rw [mul_add, add_mul, u.choose_spec s a e, v.choose_spec s a e]⟩
      | smul x _ _ u => exact ⟨x * u.choose, fun s a e => by rw [mul_left_comm, u.choose_spec s a e, smul_eq_mul, mul_assoc]⟩)
    unique (fun c => by simpa using base (algebraMap k A c)) fun b c x y u v => by
      obtain ⟨⟨K, top, h⟩, K', top', h'⟩ := And.intro (onto b) (onto c)
      constructor <;> refine fun s a e => cancel top fun t m => cancel top' fun t' m' => (h t m).elim fun n z => (h' t' m').elim fun n' z' => ?_
      · have := congr (a := s * (t' * n + t * n')) (b := t' * (t * a)) (by simp only [map_mul, map_add, ← e, ← z, ← z']; ring)
        simp only [map_mul, map_add, ← u _ _ z, ← v _ _ z'] at this
        linear_combination this
      · have := congr (a := s * (n * n')) (b := t' * (t * a)) (by simp only [map_mul, ← e, ← z, ← z']; ring)
        simp only [map_mul, ← u _ _ z, ← v _ _ z'] at this
        linear_combination this
  exact ⟨φ, fun a => unique _ _ _ (h _) (base a), fun χ e => AlgHom.ext fun b => unique b _ _ (fun s a z => by simpa [e] using congrArg χ z) (h b)⟩

variable [IsAlgClosed k] {P : Variety k} [P.Projective] {d : ℕ} {T : Z → Germ P d}

omit [IsAlgClosed k] in
theorem Model.existsUnique_lift (M : Model T) (ψ : P.A →ₐ[k] R) (top : P.irr.map ψ = ⊤) (n : ℕ)
    (h : ∀ s : P.Form, (∀ z, n ≤ ((T z).eval s.val).order) → ψ s.val = 0) :
    ∃! φ : M.X.A →ₐ[k] R, (∀ a, φ (M.map.ring a) = ψ a) ∧ ∀ s : M.X.Form, (∀ z, n ≤ ((M.germ z).eval s.val).order) → φ s.val = 0 := by
  let J := M.X.core (⨅ z, (small n).comap (M.germ z).eval)
  have hJ {g a} (ha : a ∈ M.X.deg g) : a ∈ J ↔ ∀ z, n ≤ ((M.germ z).eval a).order := (mem_core ha).trans Ideal.mem_iInf
  let f := (Ideal.Quotient.mkₐ k J).comp M.map.alg
  have pt (z) (s : P.Form) : M.map.ring s.val ∈ (M.germ z).pt.ideal ↔ s.val ∈ (T z).pt.ideal := by
    rw [Germ.mem_pt _ (M.map.map_mem s.mem), M.germ_map, Germ.mem_pt _ s.mem]
  have near {g a} (ha : a ∈ M.X.deg g) (x : P.Point) : ∃ s : P.Form, s.val ∉ x.ideal ∧ ∃ b, f s.val * Ideal.Quotient.mk J a = f b := by
    obtain ⟨g, rfl⟩ := M.bijective.2 g
    by_cases m : x ∈ M.map.pt '' M.X.zeros M.I
    · obtain ⟨x, m, rfl⟩ := m
      obtain ⟨y, l, max⟩ := x.exists_isMax
      obtain ⟨z, rfl⟩ := M.exists_pt (mem_zeros_of_le m l) max
      obtain ⟨s, hs, b, hb, e⟩ := M.formal ha z n
      exact ⟨s, fun m => hs ((pt z s).1 (l ((M.map.mem_pt s.mem).1 m))), b, Ideal.Quotient.eq.2 <|
        (hJ (sub_mem (M.X.mul_mem (M.map.map_mem s.mem) ha (by simp [add_comm])) (M.map.map_mem hb))).2 (by simpa [M.germ_map])⟩
    obtain ⟨s, z, hs⟩ := exists_form (I := P.vanishing _) fun l => m ((zeros_vanishing (M.map.isClosedMap _ (isClosed_zeros M.I))).le l)
    refine ⟨s ^ n, mt (x.isPrime.mem_of_pow_mem n) hs, 0, (mul_eq_zero_of_left ?_ _).trans f.map_zero.symm⟩
    refine Ideal.Quotient.eq_zero_iff_mem.2 ((hJ (M.map.map_mem (s ^ n).mem)).2 fun y => (M.germ y).eval_mem_small ?_)
    rw [Form.val_pow, map_pow]
    exact Ideal.pow_mem_pow ((M.map.mem_pt s.mem).1 (mem_vanishing.1 z _ ⟨_, le_of_forms fun s m => (M.mem_I s).1 m y, rfl⟩)) n
  obtain ⟨φ, e, unique⟩ := existsUnique_extension f ψ (fun a z => P.O.mem_of_proj_mem (S := RingHom.ker ψ) fun g => h ⟨g, _, P.O.proj_mem g a⟩ <| by
      have := M.X.O.proj_mem_of_mem (S := J) (m := M.map.ring a) (Ideal.Quotient.eq_zero_iff_mem.1 z) (M.map.deg g)
      rw [P.O.proj_comm M.X.O M.map.ring M.bijective.1 fun _ _ => M.map.map_mem, hJ (M.map.map_mem (P.O.proj_mem g a))] at this
      simpa [M.germ_map] using this)
    (Ideal.Quotient.mk_surjective.forall.2 fun a => by
      induction a using M.X.O.induction with
      | mem g a ha =>
        choose s hs e using near ha
        refine ⟨.span (.range fun x => (s x).val), Ideal.radical_eq_top.1 (top_unique (top.ge.trans
          ((Ideal.map_mono ((irr_le_radical_span s).2 fun x => ⟨x, hs x⟩)).trans (Ideal.map_radical_le _)))), fun t m => ?_⟩
        induction m using Submodule.span_induction with
        | mem _ m => exact m.elim fun x z => z ▸ e x
        | zero => exact ⟨0, by simp⟩
        | add _ _ _ _ u v => exact u.elim fun x u => v.elim fun y v => ⟨x + y, by simp only [map_add, add_mul, u, v]⟩
        | smul c _ _ u => exact u.elim fun x u => ⟨c * x, by simp only [smul_eq_mul, map_mul, mul_assoc, u]⟩
      | add a b u v =>
        obtain ⟨⟨K, top, u⟩, K', top', v⟩ := And.intro u v
        exact ⟨K * K', by simp [Ideal.map_mul, top, top'], fun s m => (u s (Ideal.mul_le_inf m).1).elim fun x e =>
          (v s (Ideal.mul_le_inf m).2).elim fun y e' => ⟨x + y, by simp only [map_add, mul_add, e, e']⟩⟩)
  refine ⟨φ.comp (Ideal.Quotient.mkₐ k J), ⟨e, fun s z => by simp [Ideal.Quotient.eq_zero_iff_mem.2 ((hJ s.mem).2 z)]⟩, fun χ c => ?_⟩
  rw [← unique (Ideal.Quotient.liftₐ J χ fun _ m => le_of_forms (J := RingHom.ker χ) (fun s m => c.2 s ((hJ s.mem).1 m)) m) c.1]
  rfl

end ArthurParameters.Carrier.Germs
