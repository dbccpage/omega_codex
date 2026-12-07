# The Simplex Topological Architecture

## Moving Beyond the von Neumann Bottleneck: OS, VM, Network, and Storage as Obstruction Theory

### 1. Introduction: The Topological Authority Machine

Since the 1950s, computing has been paralyzed by the von Neumann architecture: the arbitrary separation of CPU (processing) and RAM (state), bound together by time-dependent, heuristic synchronization. Codd's Relational Model formalized classical data storage, but it inherited the same classical physics: data as a fixed, objective state.

Modern distributed systems expose the fallacy of this regime. Data is observer-relative, perspectival, and subject to conflict. We currently manage this via "cheats": locks, MVCC, cache invalidation heuristics, and TCP/IP handshakes--all external to the algebra of the system itself.

The Simplex Architecture abandons heuristics and treats the entire computing stack as a **Topological Authority Machine**. Every operation follows the strict system-wide doctrine of layered authority:
\[
\boxed{
X \xrightarrow{\mathcal R} R_X \xrightarrow{\rho} s_X \xrightarrow{D} P_s \xrightarrow{\operatorname{FOC}} C_s \xrightarrow{\tau} \mathbb T+\mathbb F.
}
\]

### 2. SimplexOS (and SimplexVM): The Topological Kernel

Classical operating systems manage time-slicing, context switching, and virtual memory. SimplexOS operates outside of arbitrary time. The CPU/RAM dichotomy is replaced by a Topological Obstruction Runtime.

* **Processes as Local Sections:** RAM is dead; memory is a mathematical `sheaf`. Processes are not separated by hackable pagetables; they are mathematically `disjoint` categories.
* **Syscalls as Certified Adjunctions:** A syscall is an `adjunction` passing a `functional` between the user-space presheaf and the kernel-space `topos`.
* **Scheduler as FOC Verifier:** The OS does not schedule threads based on priority queues. It evaluates quotient obstructions (\(Q^1 = C^1 / \operatorname{im}(d_0)\)). Exact processes execute (repair). Survivors are halted pending a certified lift. Deadlocks are mathematically impossible.

### 3. SimplexStor: The Continuum Completion

Storage classically writes objective truth to a block device. SimplexStor treats disk as the **Continuum Completion** (\(\mathsf{CODA-CS}\)).

* **Disk as Limit Object:** Storage is the coherent limit of finite shadows: \(X \simeq \lim_{\lambda} i_3(A_\lambda)\).
* **Reads/Writes as Finite-Shadow Descent:** You cannot read "raw data." You extract a cofinal authorized finite shadow.
* **Cache Invalidation as Quotient Repair:** Heuristic cache eviction (LRU, TTL) is replaced by exact homology. A cache is invalidated only if the quotient obstruction class \([x] \in Q^1\) is nonzero.

### 4. SimplexSec: The Access Kernel

Classical security relies on heuristic perimeter checks, static credentials, and memory boundaries that are routinely bypassed. SimplexSec redefines security as **terminalized authority events**.

* **Identity & Authorization:** Identities are representation types; authorization is certified finite descent.
* **Capabilities & Memory Safety:** Pointers are HoTT-style path equivalences. An unauthorized memory access mathematically types as an invalid transport, making buffer overflows structurally impossible.
* **Attack Classes as Refusals:** Malicious payloads, privilege escalation, and side-channels are not arbitrary execution paths; they are mathematically forced to terminalize as \(\mathsf{Refused}\) or \(\mathsf{TransportViolation}\).

### 5. SimplexNet & SimplexIP: Routing as Representation Transport

TCP/IP assumes the network is a leaky pipe managed by ACKs and timeouts. SimplexNet redefines networking as **Representation Transport** (\(\mathsf{CODA-MUR}\)).

* **Routing is Transport (\(\chi_F\)):** Moving data from Node A to Node B is a representation morphism \(F: A \to B\). Axiom A2 demands that authority cannot move without a transport certificate \(\chi_F\).
* **Switches are Diagram Commutators:** Network switches evaluate diagram commutativity. If a path does not commute, the packet is not dropped heuristically; it terminalizes immediately into \(\mathsf{Refused}\).

### 6. Minimal Prototype & First Build Targets

We will not build a full OS from scratch. We start with a minimal **Authority Kernel**.
Our first build targets are:

1. **SimplexSec Access Kernel**
2. **SimplexStor Shadow Store**
3. **SimplexOS Scheduler Toy Model**
4. **SimplexNet Transport Toy Model**

#### The Practical Starting Point: SimplexSec Access Kernel

The smallest, executable version of the doctrine is the access kernel. It evaluates a request tuple and forces terminalization:
\[
\boxed{
(u, o, op, c) \mapsto \mathsf{AcceptCertified} \quad\text{or}\quad \mathsf{Refused / NoRule / TransportViolation / Budget}
}
\]
By building this kernel first, we immediately establish the \(\operatorname{FOC}\) and \(\tau\) logic in executable Rust code.
