import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.StaircaseDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.O
open Ch ArtinAllFields.Cx Finset
open ArtinSoluble.Z.K (cob_add cob_map)
variable {p N : ℕ} {K L R G G₀ E M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G] [MulSemiringAction G L]
  [Group G₀] [AddCommGroup E] [AddCommGroup M] (Y : Side p L) (S : Set (Pl L))

def preFam (D : ℕ) : AddSubgroup (Fam p N L G) := .ofSub {A | IsPreFam Y D A} ⟨0, rfl, fun _ _ => .zero, fun _ _ _ => rfl⟩ fun _ a _ b =>
  ⟨by simp [a.nil, b.nil], fun x g => (a.sup x g).mono₂ (b.sup x g) (by simp +contextual), by simp [a.eqv, b.eqv]⟩

def preKer : AddSubgroup (EqKer N L R G) := .ofSub {B | IsPreKer Y S B} ⟨0, rfl, by simp [Kron.IsDist], fun _ _ _ _ => rfl⟩ fun _ a _ b =>
  ⟨by simp [a.nil, b.nil], fun s U V t t' d => by simp [a.dist s U V t t' d, b.dist s U V t t' d]; ring, fun γ s U t => by simp [a.eqv γ s U t, b.eqv γ s U t]⟩

def dKer (B : EqKer N L R G) : EqKer N L R G := fun s U => cob (B · U) s

structure IsPairing (σ : G) (op : ℕ → ℕ → Fam p N L G → EqKer N L R G → E) (bd : E →+ E) (c : ℕ → E →+ E) (deg : ℤ → AddSubgroup E) (st : AddSubgroup E) : Prop where
  fam {D} {A : Fam p N L G} (τ) : A ∈ preFam Y D → famAct τ A ∈ preFam Y D
  ker {B : EqKer N L R G} (τ) : B ∈ preKer Y S → kerAct τ B ∈ preKer Y S
  c_mul i j x : c i (c j x) = c (j + i) x
  c_p x : c p x = x
  c_bd τ x : bd (c τ x) = c τ (bd x)
  c_deg τ n : ∀ x ∈ deg n, c τ x ∈ deg n
  c_st τ : ∀ x ∈ st, c τ x ∈ st
  left {D A A' A''} (g B) : A ∈ preFam Y D → A' ∈ preFam Y D → A'' ∈ preFam Y D → EqGood Y A'' (A + A') → op D g A'' B = op D g A B + op D g A' B
  right {g B B' B''} (D A) : B ∈ preKer Y S → B' ∈ preKer Y S → B'' ∈ preKer Y S →
    (∀ (s : List _) U, s.length = g + 1 → Kron.IsTest (eqSite N R G Y S).dom U → B'' s U = B s U + B' s U) → op D g A B'' = op D g A B + op D g A B'
  gal {D A B} : A ∈ preFam Y D → B ∈ preKer Y S → ∀ g j, c j (op D g A B) = op D g (famAct (σ ^ j) A) (kerAct (σ ^ j) B)
  mem_deg {D g n A B} : A ∈ preFam Y D → B ∈ preKer Y S → (D : ℤ) - (g : ℕ) = n → op D g A B ∈ deg n
  mem_st {D g A B} : A ∈ preFam Y D → B ∈ preKer Y S → (∀ a, A (List.map (·.1, 1) a) = A a) → (∀ s, B (List.map (·.1, 1) s) = B s) → op D g A B ∈ st
  leib {D D' A A' B} : A ∈ preFam Y D → A' ∈ preFam Y D' → B ∈ preKer Y S → (-1 : ℤ) ^ D' = -1 * (-1) ^ D → EqGood Y (dFam A) A' →
    ∀ g, bd (op D g A B) = op D' g A' B - (-1 : ℤ) ^ (D + g) • op D (g + 1) A (dKer B)

variable {Y S}

theorem dKer_mem {B : EqKer N L R G} (b : B ∈ preKer Y S) : dKer B ∈ preKer Y S :=
  ⟨rfl, fun s U V t t' d => by simp only [dKer, IsPreKer.dist b _ U V t t' d, cob_add], fun γ s U t => by simp only [dKer, cob_map, IsPreKer.eqv b γ _ U t]⟩

theorem fund_mem {f} (hf : IsEqFund (N := N) (G := G) Y f) : (fun a t => (f a t : ZMod p)) ∈ preFam Y (dimX L N - 1) :=
  ⟨by ext; simp [hf.fund.nil], fun a g => (hf.fund.per a g).toSup.mono (by simp +contextual), fun γ a t => congrArg _ (hf.fund.eqv γ a t)⟩

theorem cochain_mem {e} (he : (eqSite N R G Y S).IsCochain e) : e ∈ preKer Y S :=
  ⟨he.nil, fun s => he.dist s trivial, fun γ s U t => (one_mul _).symm.trans (he.sym _ (.inl ⟨γ, rfl⟩) s U trivial t)⟩

theorem famAct_inv (τ : G) (A : Fam p N L G) : famAct τ (famAct τ⁻¹ A) = A := by
  ext a t; simp [famAct, Function.comp_def, Set.image_image, ← adelicGeneralLinearMap_comp, ← vertexEmbeddingMap_comp, ← gal_mul]

theorem hom_alt (f : M →+ E) (n x) : f (alt p n x) = alt p n fun j => f (x j) := by unfold alt; split_ifs <;> simp
theorem alt_in {P : AddSubgroup M} {x : ℕ → M} (m : ∀ j, x j ∈ P) (n) : alt p n x ∈ P := by
  unfold alt; split_ifs; exacts [sub_mem (m _) (m _), sum_mem fun _ _ => m _]
theorem alt_par {n m} (e : n % 2 = m % 2) (x : ℕ → M) : alt p n x = alt p m x := by simp only [alt, Nat.even_iff, e]

theorem kerAct_id (B : EqKer N L R G) : kerAct 1 B = B := by ext; simp [kerAct, generalLinearEmbeddingMap, Prod.map_def]

theorem low_inv {σ : G} {i : K →+* L} {e B H : EqKer N L R G} {e₀ : EqKer N K R G₀} {v} (b : IsKernelStaircase Y S i σ e e₀ v B H) (s : List _) (U) (l : s.length = dimX K N)
    (t : Kron.IsTest (eqSite N R G Y S).dom U) : kerAct σ B s U = B s U := by
  have := b.closed s U t
  rw [ArtinSoluble.Z.K.cob_congr fun t _ _ => congrFun (b.degB t (by simp; omega)) U, alt_par (m := 0) (by omega)] at this
  simpa [alt, kerAct_id, sub_eq_zero] using this.symm

theorem additive {P : AddSubgroup M} (θ : M → E) (h : ∀ a ∈ P, ∀ b ∈ P, θ (a + b) = θ a + θ b) :
    θ 0 = 0 ∧ (∀ x : ℕ → M, (∀ j, x j ∈ P) → ∀ p n, θ (alt p n x) = alt p n fun j => θ (x j)) ∧ ∀ a ∈ P, ∀ b ∈ P, ∀ n : ℤ, θ (a - n • b) = θ a - n • θ b := by
  let f : P →+ E := .mk' (θ ·) fun a b => h _ a.2 _ b.2
  exact ⟨f.map_zero, fun x m p n => (congrArg θ (hom_alt P.subtype n fun j => ⟨_, m j⟩)).symm.trans (hom_alt f n _),
    fun a x b y n => (f.map_sub ⟨a, x⟩ (n • ⟨b, y⟩)).trans (by rw [map_zsmul]; rfl)⟩

theorem IsPairing.stairs {σ : G} {op bd c deg} {st : AddSubgroup E} (P : IsPairing (N := N) (R := R) Y S σ op bd c deg st) {i : K →+* L} {k m : ℕ}
    (hk : dimX K N = k + 2) (hm : dimX L N = k + 1 + m + 1) (m0 : m ≠ 0) {f f₀ e e₀} (hf : IsEqFund Y f) (he : (eqSite N R G Y S).IsCocycle (dimX L N - 1) e)
    {u v A H B H'} (a : IsFundamentalStaircase (G₀ := G₀) Y i σ f f₀ u A H) (b : IsKernelStaircase (G₀ := G₀) Y S i σ e e₀ v B H') :
    ∃ z ∈ deg 0, z ∈ st ∧ bd z = 0 ∧ c 1 z = z ∧ (∃ h ∈ deg 1, c 1 h = h ∧ op (dimX L N - 1) (dimX L N - 1) (fun a t => f a t) e - z = bd h) ∧
      ∃ F ∈ st, z = ∑ j ∈ range p, c j F + op (dimX K N - 1) (dimX K N - 1) (A 0) B := by
  have pA (n) : A n ∈ preFam Y (k + 1 + n) := by have := a.preA n; rwa [hk] at this
  have pH : H ∈ preFam Y (k + 1 + m + 1) := hm ▸ a.preH
  have pf : (fun a t => (f a t : ZMod p)) ∈ preFam Y (k + 1 + m) := (by omega : dimX L N - 1 = k + 1 + m) ▸ fund_mem hf
  have pe := cochain_mem he.1
  have l (D g B) := additive (op D g · B) fun _ a _ b => P.left g B a b (add_mem a b) fun _ _ => rfl
  have r (D g A) := additive (op D g A) fun _ a _ b => P.right D A a b (add_mem a b) fun _ _ _ _ => rfl
  have cl {D A A'} (x : A ∈ preFam Y D) (y : A' ∈ preFam Y D) (e : EqGood Y A A') (g B) : op D g A B = op D g A' B := by
    rw [P.left g B y (zero_mem _) x (by simpa), (l ..).1, add_zero]
  have cr {D A g B B'} (x : B ∈ preKer Y S) (y : B' ∈ preKer Y S)
      (e : ∀ (s : List _) U, s.length = g + 1 → Kron.IsTest (eqSite N R G Y S).dom U → B s U = B' s U) : op D g A B = op D g A B' := by
    rw [P.right D A y (zero_mem _) x (by simpa), (r ..).1, add_zero]
  have zr {D A g B} (x : B ∈ preKer Y S) (e : ∀ (s : List _) U, s.length = g + 1 → Kron.IsTest (eqSite N R G Y S).dom U → B s U = 0) : op D g A B = 0 :=
    (cr x (zero_mem _) e).trans (r ..).1
  have ce (τ D g A) : op D g A (kerAct τ e) = op D g A e :=
    cr (P.ker τ pe) pe fun s U _ t => (one_mul _).symm.trans (he.sym _ (.inr ⟨τ, rfl⟩) s U trivial t)
  have app (n) (x : ℕ → EqKer N L R G) (s U) : alt p n x s U = alt p n (x · s U) := by unfold alt; split_ifs <;> simp
  obtain ⟨T, T0, T1⟩ : ∃ T : ℕ → E →+ E, (∀ x, T 0 x = x) ∧ ∀ n x, T (n + 1) x = ∑ j ∈ range p, c j x :=
    ⟨fun n => if n = 0 then .id E else ∑ j ∈ range p, c j, by simp, by simp⟩
  have shift (x) (n : ℕ) : ∑ j ∈ range p, c (j + n) x = ∑ j ∈ range p, c j x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have := (sum_range_succ' (fun j => c (j + n) x) p).symm.trans (sum_range_succ _ _)
      simpa [← P.c_mul n p, P.c_p, ih, add_assoc, add_comm 1] using this
  have Tbd (n x) : bd (T n x) = T n (bd x) := by cases n <;> simp [T0, T1, P.c_bd]
  have Tmem {Q : AddSubgroup E} (q : ∀ τ, ∀ x ∈ Q, c τ x ∈ Q) (n) {x} (y : x ∈ Q) : T n x ∈ Q := by
    cases n <;> simp only [T0, T1]; exacts [y, sum_mem fun _ _ => q _ _ y]
  have c0 {X} (x : X ∈ preKer Y S) (g) (j : ℕ) : c j (op (k + 1) g (A 0) X) = op (k + 1) g (A 0) (kerAct (σ ^ j) X) := by
    induction j with
    | zero => rw [P.gal (pA 0) x]; congr 1; ext; simp [famAct, List.map_id'' vertexEmbeddingMap_id]
    | succ j ih =>
      rw [pow_succ, ← P.c_mul, ih, P.gal (pA 0) (P.ker _ x), pow_one, cl (P.fam σ (pA 0)) (pA 0) a.invA]
      congr 1; ext s U
      simp only [kerAct, List.map_map, Set.image_image, gal_mul, finiteAdeleEmbeddingMap_comp, Matrix.map_map, RingHom.coe_comp, mul_assoc]; rfl
  have tel {X X'} (x : X ∈ preKer Y S) (x' : X' ∈ preKer Y S) (g) (top : ∀ s : List _, s.length = g + m + 2 → X s = 0)
      (e : ∀ n (s : List _) U, s.length = g + n + 2 → Kron.IsTest (eqSite N R G Y S).dom U →
        X' s U = alt p (n + 1) (fun j => kerAct (σ ^ j) X s U) - (-1 : ℤ) ^ (k + 1 + g) • cob (X · U) s) :
      bd (∑ n ∈ range (m + 1), T n (op (k + 1 + n) (g + n) (A n) X)) = ∑ n ∈ range (m + 1), T n (op (k + 1 + n) (g + 1 + n) (A n) X') := by
    have px (j : ℕ) := P.ker (σ ^ j) x
    let w (n) := T n (op (k + 1 + n) (g + n + 1) (A n) (alt p (n + 1) fun j => kerAct (σ ^ j) X))
    have step (n) {D' A'} (y : A' ∈ preFam Y D') (o : (-1 : ℤ) ^ D' = -1 * (-1) ^ (k + 1 + n)) (q : EqGood Y (dFam (A n)) A') :
        bd (T n (op (k + 1 + n) (g + n) (A n) X)) - T n (op (k + 1 + n) (g + 1 + n) (A n) X') = T n (op D' (g + n) A' X) - w n := by
      rw [Tbd, P.leib (pA n) y x o q, add_right_comm g 1 n, neg_one_pow_congr (n := k + 1 + g) (by simp only [Nat.even_iff]; omega),
        cr x' (sub_mem (alt_in (p := p) px (n + 1)) (zsmul_mem (dKer_mem x) ((-1) ^ (k + 1 + g)))) fun s U a t => by rw [e n s U a t, ← app]; rfl,
        (r ..).2.2 _ (alt_in px _) _ (dKer_mem x)]
      simp only [map_sub, w]; abel
    have wm : w m = 0 := by
      simp only [w]; rw [zr (alt_in px _) fun s U a _ => by rw [app]; simp [alt, kerAct, top, a], map_zero]
    rw [← sub_eq_zero, map_sum, ← sum_sub_distrib, sum_range_succ', step 0 (zero_mem (preFam Y k)) (by ring) a.zero, (l ..).1,
      sum_congr rfl (g := fun n => w n - w (n + 1)), sum_range_sub', wm]
    · simp
    rintro (_ | n) lt
    · rw [step _ (pA 0) (by ring) a.one, sub_left_inj]
      simp only [w, (r ..).2.1 _ px, T0, T1]; simp [alt, c0 x]
    · have pa (j : ℕ) := P.fam (σ⁻¹ ^ j) (pA (n + 1))
      rw [step _ (alt_in pa _) (by ring) (a.step n (by simp at lt; omega)), sub_left_inj]
      simp only [w, (r ..).2.1 _ px, (l ..).2.1 _ pa, hom_alt (T _)]
      simp only [T1]
      refine (alt_par (n := n) (m := n + 1 + 1) (by omega) _).trans (congrArg _ (funext fun j => ?_))
      rw [← shift _ j]
      simp only [add_comm _ j, ← P.c_mul, P.gal (pa j) x _ j]
      simp only [inv_pow, famAct_inv]; rfl
  have inv {X} (x : X ∈ preKer Y S) (g) (e : ∀ (s : List _) U, s.length = g + 1 → Kron.IsTest (eqSite N R G Y S).dom U → kerAct σ X s U = X s U) :
      c 1 (∑ n ∈ range (m + 1), T n (op (k + 1 + n) (g + n) (A n) X)) = ∑ n ∈ range (m + 1), T n (op (k + 1 + n) (g + n) (A n) X) := by
    refine (map_sum ..).trans (sum_congr rfl ?_)
    rintro (_ | n) -
    · simpa [T0, cr (P.ker σ x) x e] using c0 x g 1
    · simp only [T1, map_sum, P.c_mul, shift]
  have sA (n g) := P.mem_st (g := g) (pA n) b.preB (a.strict n) b.strict
  refine ⟨_, sum_mem fun n _ => Tmem (P.c_deg · _) n (P.mem_deg (pA n) b.preB (sub_self _)), sum_mem fun n _ => Tmem P.c_st n (sA ..), ?_,
    inv b.preB (k + 1) fun s U a => low_inv b s U (by omega),
    ⟨op (k + 1 + m + 1) (k + 1 + m) H e - ∑ n ∈ range (m + 1), T n (op (k + 1 + n) (k + n) (A n) H'),
      sub_mem (P.mem_deg pH pe (by omega)) (sum_mem fun n _ => Tmem (P.c_deg · _) n (P.mem_deg (pA n) b.preH (by omega))), ?_, ?_⟩,
    _, sum_mem (t := range m) fun n _ => sA (n + 1) (k + 1 + (n + 1)), ?_⟩
  · rw [tel b.preB (zero_mem _) _ (fun s a => b.degB s (by simp; omega)) fun n s U a t => ?_]
    · simp [(r _ _ _).1]
    rw [b.closed s U t, Even.neg_one_pow ⟨_, rfl⟩, one_smul, alt_par (m := s.length + dimX K N) (by omega), sub_self]; rfl
  · rw [map_sub, P.gal pH pe, ce, pow_one, cl (P.fam σ pH) pH a.invH, inv b.preH k fun s U a t => ?_]
    have := b.htpy s U t
    rw [b.degB s (by simp; omega), he.deg s (by omega), ArtinSoluble.Z.K.cob_congr fun t _ _ => congrFun (b.degH t (by simp; omega)) U, alt_par (m := 0) (by omega)] at this
    simpa [alt, kerAct_id, sub_eq_zero] using this.symm
  · have pa (j : ℕ) := P.fam (σ ^ j) (pA m)
    rw [map_sub, P.leib pH (sub_mem pf (zsmul_mem (alt_in (p := p) pa 1) 1)) pe (by ring), zr (dKer_mem pe) fun s U _ => he.closed s U trivial,
      (l ..).2.2 _ pf _ (alt_in pa _), (l ..).2.1 _ pa,
      tel b.preH ((preKer Y S).sub_mem b.preB (zsmul_mem pe 1)) _ (fun s a => b.degH s (by simp; omega)) fun n s U a t => ?_]
    · have : ∑ n ∈ range (m + 1), T n (op (k + 1 + n) (k + 1 + n) (A n) e) = alt p 1 fun j => op (k + 1 + m) (k + 1 + m) (famAct (σ ^ j) (A m)) e := by
        rw [sum_eq_single_of_mem m (by simp) fun n _ ne => by rw [zr pe fun s U _ _ => congrFun (he.deg s (by omega)) U, map_zero]]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0
        simp [alt, T1, P.gal (pA _) pe, ce]
      simp only [(r _ _ _).2.2 _ b.preB _ pe]
      simp only [one_smul, map_sub, sum_sub_distrib, this, hm, Nat.add_sub_cancel, smul_zero]; abel
    · rw [Odd.neg_one_pow ⟨k, by ring⟩, alt_par (m := s.length + dimX K N + 1) (by omega)]
      simp [b.htpy s U t, add_comm]
    · intro x g
      rw [Pi.sub_apply, show (fun t => (f x t : ZMod p)) = _ from a.top x g, show dimX L N - dimX K N = m by omega]; simp [alt]
  · simp only [sum_range_succ', T0, T1, map_sum, hk]; rw [sum_comm]; rfl

end ArtinAllFields.SphereSpectrum.BrauerQuotient.O
