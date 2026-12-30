import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.Frame

namespace ArthurParameters.Spectator.Round

open RamanujanBound Variety Function Module Filter

noncomputable section

variable {k K E E' E'' G ι : Type} [Field k] {r : ℕ} [CommRing K] [Algebra k K] {S : ℤ → Submodule k K} {t : Fin (r + 1) → K} {ℜ : (base k r).Alg}
  [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E'] [AddCommGroup E''] [Module K E''] [AddCommGroup G] {d e : ℤ} {R : Rees ℜ S t} {F : K →+* K}
  {M : Lattice R F E} {M' : Lattice R F E'} {M'' : Lattice R F E''} {z : ℜ.B} {ν : Bundle ℜ → G}

namespace Frame

theorem exists_raise (U : Frame M) : ∀ᶠ n in atTop, ∃ V : Frame M, V.twist = n ∧ ∃ A, Rep U V 0 id A := by
  classical
  refine eventually_atTop.2 ⟨U.twist, fun n l => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨{ ι := Fin (r + 1) × U.ι, twist := U.twist + n, c := n + U.c
            l a := (U.l a.2).comp (DistribSMul.toAddMonoidHom E (F (t a.1 ^ n)))
            l_smul a z v := by simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, U.l_smul, mul_left_comm z]
            l_mem a e v m := by simpa [add_assoc, add_comm] using U.l_mem a.2 (M.pow m a.1 n rfl)
            x i a := if a.1 = i then U.x i a.2 else 0
            x_mem i a := by split_ifs; exacts [M.cast (U.x_mem ..), zero_mem _]
            sum i e v m := by simpa [Fintype.sum_prod_type, pow_add, smul_smul, mul_comm] using U.sum i (M.pow m i n rfl) }, rfl,
    fun a b => if b = a.2 then coord ℜ a.1 ^ n else 0, fun m => M.cast m, fun a b => ?_, fun m a => ?_⟩
  · split_ifs; exacts [by simpa using deg_pow a.1 n, zero_mem _]
  · exact .trans (by simp [apply_ite R.hom, R.hom_coord]) (U.l_smul a.2 (t a.1 ^ n) _).symm

open Classical in
theorem rep_select {U : Frame M} {V : Frame M'} (eq : V.twist = U.twist) {φ : E → E'} (maps : ∀ e, ∀ v ∈ M e, φ v ∈ M' e) (f : V.ι → U.ι)
    (h : ∀ a v, U.l (f a) v = V.l a (φ v)) : ∃ A, Rep U V 0 φ A :=
  ⟨fun a b => if b = f a then 1 else 0, fun m => M'.cast (maps _ _ m), fun a b => by
    split_ifs; exacts [by simpa [eq] using deg_pow (ℜ := ℜ) 0 0, zero_mem _], fun _ a => by simp [apply_ite R.hom, h]⟩

theorem exists_extend (U : Frame M) (V : Frame M') (eq : V.twist = U.twist) (φ : E →ₗ[K] E') (maps : ∀ e, ∀ v ∈ M e, φ v ∈ M' e) :
    ∃ W : Frame M, W.twist = U.twist ∧ (∃ A, Rep W U 0 id A) ∧ ∃ A, Rep W V 0 φ A :=
  ⟨{ ι := U.ι ⊕ V.ι, twist := U.twist, c := U.c
     l := Sum.elim U.l fun a => (V.l a).comp φ
     l_smul a z v := by cases a <;> simp [U.l_smul, V.l_smul]
     l_mem a e v m := by cases a; exacts [U.l_mem _ m, eq ▸ V.l_mem _ (maps _ _ m)]
     x i := Sum.elim (U.x i) 0
     x_mem i a := by cases a; exacts [U.x_mem .., zero_mem _]
     sum i e v m := by simpa using U.sum i m }, rfl,
    by refine rep_select ?_ (fun _ _ => id) ?_ ?_; exacts [rfl, Sum.inl, fun _ _ => rfl], by refine rep_select ?_ maps ?_ ?_; exacts [eq, Sum.inr, fun _ _ => rfl]⟩

theorem eq_of_rep (h : AdditiveOn z ν) (hz : z ∈ ℜ.deg d) {U V : Frame M} {A} (f : Rep U V 0 id A) : ν V.bundle = ν U.bundle := by
  let O : Lattice R F E := ⟨⊥, by simp +contextual⟩
  let Z : Frame O := ⟨Empty, 0, 0, nofun, nofun, nofun, nofun, nofun, by simp +contextual [O]⟩
  have key {U V : Frame M} {A} (f : Rep U V 0 id A) : ν V.bundle = ν U.bundle + ν Z.bundle := h _ _ _ <|
    (Short.of_zero (d := d) (M'' := O) (φ := .id) (ψ := 0) (by simp) (by simp) fun _ => ⟨0, .id, 0, by simp +contextual [O]⟩).isExtOn hz f (B := 0)
      ⟨fun _ => zero_mem _, fun _ _ => zero_mem _, fun _ a => a.elim⟩
  rw [key f, ← key (by simpa [← Function.id_def] using U.rep_pow 0 0)]

theorem additive_eq (h : AdditiveOn z ν) (hz : z ∈ ℜ.deg d) (U V : Frame M) : ν U.bundle = ν V.bundle := by
  obtain ⟨n, ⟨U', a, _, f⟩, V', b, _, g⟩ := (U.exists_raise.and V.exists_raise).exists
  obtain ⟨W, -, ⟨_, f'⟩, _, g'⟩ := U'.exists_extend V' (b.trans a.symm) .id fun _ _ => id
  rw [← eq_of_rep h hz f, ← eq_of_rep h hz g, eq_of_rep h hz f', eq_of_rep h hz g']

theorem of_retract [Fintype ι] {N : ι → Lattice R F E'} (h : ∀ a, Nonempty (Frame (N a))) (p : ι → E →ₗ[K] E') (maps : ∀ a e, ∀ v ∈ M e, p a v ∈ N a e)
    (n : ℕ) (σ : Fin (r + 1) → ι → E' →ₗ[K] E) (hσ : ∀ i a e, ∀ v ∈ N a e, σ i a v ∈ M (e + n))
    (sum : ∀ i e, ∀ v ∈ M e, ∑ a, σ i a (p a v) = F (t i ^ n) • v) : Nonempty (Frame M) := by
  obtain ⟨m, H⟩ := (eventually_all.2 fun a => (h a).some.exists_raise).exists
  choose U tw _ using H
  obtain ⟨c, l⟩ := Finite.exists_le fun a => (U a).c
  refine ⟨{ ι := Σ a, (U a).ι, twist := m, c := c + n
            l a := ((U a.1).l a.2).comp (p a.1)
            l_smul a z v := by simp [Frame.l_smul]
            l_mem a e v h := tw a.1 ▸ (U _).l_mem _ (maps _ _ _ h)
            x i a := F (t i ^ (c - (U a.1).c)) • σ i a.1 ((U a.1).x i a.2)
            x_mem i a := M.pow (hσ _ _ _ _ ((U _).x_mem ..)) _ _ (by have := l a.1; have := tw a.1; omega)
            sum i e v h := ?_ }⟩
  rw [Fintype.sum_sigma, pow_add, map_mul, mul_smul, ← sum i e v h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← pow_sub_mul_pow _ (l a), map_mul, mul_smul, ← map_smul (σ i a), ← (U a).sum i (maps a e v h), map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; exact smul_comm ..

end Frame

open Classical in
def Lattice.cls (M : Lattice R F E) (ν : Bundle ℜ → G) : G := if h : Nonempty (Frame M) then ν h.some.bundle else 0

def Lattice.pi (N : ι → Lattice R F E) (T : Finset ι) : Lattice R F (ι → E) where
  val e := .pi .univ (N · e) ⊓ .pi (↑T)ᶜ ⊥
  smul {_ _ z v} h m := ⟨fun a b => (N a).smul h (m.1 a b), fun a b => show F z • v a = 0 from smul_eq_zero_of_right _ (m.2 a b)⟩

@[simp] theorem Lattice.mem_pi {N : ι → Lattice R F E} {T v} : v ∈ Lattice.pi N T e ↔ (∀ a, v a ∈ N a e) ∧ ∀ a ∉ T, v a = 0 := by
  simp [Lattice.pi, AddSubgroup.mem_pi]

def Lattice.ker (M : Lattice R F E) (φ : E →ₗ[K] E') : Lattice R F E := ⟨fun e => M e ⊓ φ.ker.toAddSubgroup, fun h m => ⟨M.smul h m.1, φ.ker.smul_mem _ m.2⟩⟩

@[simp] theorem Lattice.mem_ker {φ : E →ₗ[K] E'} {v} : v ∈ M.ker φ e ↔ v ∈ M e ∧ φ v = 0 := .rfl

theorem Lattice.single_mem [DecidableEq ι] {N : ι → Lattice R F E} {T a v} (m : a ∈ T) (h : v ∈ N a e) : Pi.single a v ∈ Lattice.pi N T e :=
  mem_pi.2 ⟨fun b => by obtain rfl | n := eq_or_ne b a <;> simp [*], fun _ n => Pi.single_eq_of_ne' (ne_of_mem_of_not_mem m n) _⟩

theorem Frame.pi {N : ι → Lattice R F E} (h : ∀ a, Nonempty (Frame (N a))) (T) : Nonempty (Frame (.pi N T)) := by
  classical
  refine of_retract (ι := T) (h ·) (.proj ·.1) (fun _ _ _ m => (Lattice.mem_pi.1 m).1 _) 0 (fun _ a => .single K (fun _ => E) a.1)
    (fun _ a _ _ m => Lattice.single_mem a.2 (Lattice.cast m)) fun _ _ v m => (Finset.sum_coe_sort T fun a => Pi.single a (v a)).trans (funext fun a => ?_)
  simpa [Finset.sum_pi_single, eq_comm] using (Lattice.mem_pi.1 m).2 a

variable (h : AdditiveOn z ν) (hz : z ∈ ℜ.deg d)

include h hz

theorem Frame.cls_eq (U : Frame M) : M.cls ν = ν U.bundle := (dite_eq_left ⟨U⟩).trans (additive_eq h hz ..)

theorem Short.cls_eq {φ ψ} (s : Short (R.hom z) d M M' M'' φ ψ) (U : Nonempty (Frame M)) (V : Nonempty (Frame M')) (W : Nonempty (Frame M'')) :
    M'.cls ν = M.cls ν + M''.cls ν := by
  obtain ⟨n, ⟨U, a, -⟩, ⟨V, b, -⟩, W, c, -⟩ := (U.some.exists_raise.and (V.some.exists_raise.and W.some.exists_raise)).exists
  obtain ⟨V, b', -, _, g⟩ := V.exists_extend W (by omega) ψ s.right
  obtain ⟨U, -, -, _, f⟩ := U.exists_extend V (by omega) φ fun e v m => (s.left e v m).1
  rw [U.cls_eq h hz, V.cls_eq h hz, W.cls_eq h hz]
  exact h _ _ _ (s.isExtOn hz f g)

theorem cls_pi {N : ι → Lattice R F E} (f : ∀ a, Nonempty (Frame (N a))) (T) : (Lattice.pi N T).cls ν = ∑ a ∈ T, (N a).cls ν := by
  classical
  induction T using Finset.induction with
  | empty =>
    have zero {e v} (m : v ∈ Lattice.pi N ∅ e) : 0 = v := funext fun a => ((Lattice.mem_pi.1 m).2 a (by simp)).symm
    exact left_eq_add.1 <| (Short.of_zero (φ := 0) (ψ := 0) (by simp) (by simp) fun _ =>
      ⟨0, 0, 0, by simpa [-Lattice.mem_pi] using fun e v => @zero e v⟩).cls_eq h hz (Frame.pi f ∅) (Frame.pi f ∅) (Frame.pi f ∅)
  | insert a T n ih =>
    rw [Finset.sum_insert n, ← ih, add_comm]
    refine (Short.of_zero (φ := .id) (ψ := .proj a) (by simp +contextual [n]) (by simp +contextual) fun _ => ⟨0, .id - .single K (fun _ => E) a ∘ₗ .proj a,
      .single K (fun _ => E) a, by simp +contextual [n], fun e v m => ⟨?_, by simp⟩, fun e v m => ⟨Lattice.single_mem (by simp) (Lattice.cast m), by simp⟩⟩).cls_eq
      h hz (Frame.pi f _) (Frame.pi f _) (f a)
    rw [Lattice.mem_pi, ← forall_and] at m ⊢
    intro b
    obtain rfl | n := eq_or_ne b a
    exacts [by simp, by simpa [n] using m b]

end

end ArthurParameters.Spectator.Round
